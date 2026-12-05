module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2406_17820.ExtremalGraphs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2 Preliminaries, Equitable Quotients, and Extremal Spectral Radii

Section 2 preliminaries for Xu and Zhou (`arXiv:2406.17820`): subset degrees, edge counts, cut
vertices, Perron-vector edge rotation and walk-length-two identities, equitable quotient root
bounds, spectral comparison of $K_{1,1,n-2}$ and $K_{3,n-3}$, and rational bounds on $\rho(F_1)$.

## Main declarations & source correspondence

* **Edge counts & cut vertices** (Section 2, lines 174–183; Claims 3.1/4.1): `degIn`, `degIn_def`,
  `degIn_apply`, `degIn_mono`, `degIn_union_disjoint`, `inducedEdgeCount`, `inducedEdgeCount_def`,
  `inducedEdgeCount_univ`, `inducedEdgeCount_eq_card_edgeFinset_induce`,
  `two_mul_inducedEdgeCount_eq_sum_degIn`, `crossEdgeCount`, `crossEdgeCount_def`,
  `crossEdgeCount_comm`, `crossEdgeCount_eq_sum_degIn_left`, `crossEdgeCount_eq_sum_degIn_right`,
  `crossEdgeCount_self_eq_two_mul_inducedEdgeCount`, `crossEdgeCount_union_left`,
  `crossEdgeCount_union_right`, `card_edgeFinset_eq_neighborhood_partition`, `IsCutVertex`,
  `isCutVertex_def`, `isCutVertex_iff`, `isCutVertex_iff_not_connected_induce`,
  `isCutVertex_iff_exists_every_path_mem`, `exists_path_avoiding_of_not_isCutVertex`,
  `exists_component_avoiding_of_isCutVertex`, `rotateEdges_cutVertex_split`,
  `exists_rotateEdges_of_isCutVertex`.
* **Perron, equitable quotients & extremal spectra** (`\label{addedges}`,
  `\eqref{ruu}`, `\label{double2}` $n = 5$ errata):
  `adjSpectralRadius_lt_add_edge`, `adjMatrix_mulVec_eq_smul_apply`, `exists_perron_vector`,
  `exists_max_perron_vector`, `adjSpectralRadius_lt_rotateEdges_singleton`,
  `adjSpectralRadius_lt_rotateEdges_finset`, `adjSpectralRadius_sq_mul_eq_sum_degIn`,
  `adjSpectralRadius_sq_sub_mul_eq_sum_degIn`, `adjSpectralRadius_sq_le_neighborhood_bound`,
  `equitableQuotient_isRoot_and_adjSpectralRadius`, `lt_of_isGreatest_isRoot_of_forall_ge_eval_pos`,
  `lt_of_isGreatest_isRoot_of_deriv_nonneg`, `gt_of_isGreatest_isRoot_of_eval_neg_of_eval_nonneg`,
  `gt_of_isGreatest_isRoot_of_eval_neg`, `adjSpectralRadius_lt_of_equitableQuotient_eval_pos`,
  `adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv`, `adjSpectralRadius_graphK11`,
  `adjSpectralRadius_graphK3`, `adjSpectralRadius_graphK3_of_three_le`,
  `adjSpectralRadius_graphK11_lt_graphK3_iff`, `adjSpectralRadius_graphK3_lt_graphK11_iff`,
  `graphF1Partition`, `graphF1Partition_def`, `graphF1Quotient`, `graphF1Quotient_def`,
  `graphF1Poly`, `graphF1Poly_def`, `eval_graphF1Poly`, `surjective_graphF1Partition`,
  `isEquitablePartition_graphF1`, `charpoly_graphF1Quotient`, `isGreatest_isRoot_graphF1Poly`,
  `graphF1_adjSpectralRadius_bounds`, `exists_five_vertex_not_hasDCC1_gt_30861`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Subset Degree and Induced / Cross Edge Counts -/

/-- Number of neighbors of `v` in `S`, denoted $d_S(v) = |N_G(v) \cap S|$. -/
def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card
/-- Definitional unfolding of `degIn`. -/
lemma degIn_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    degIn G = fun S v ↦ (S.filter (G.Adj v)).card := by rfl
/-- Evaluation of `degIn G S v`. -/
@[simp, grind =] lemma degIn_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : degIn G S v = (S.filter (G.Adj v)).card := by rfl
/-- Monotonicity of `degIn` in the subset argument. -/
lemma degIn_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) (v : V) : degIn G S₁ v ≤ degIn G S₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
/-- Additivity of `degIn` across disjoint finsets. -/
lemma degIn_union_disjoint {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) (v : V) :
    degIn G (S₁ ∪ S₂) v = degIn G S₁ v + degIn G S₂ v := by
  rw [degIn_apply, degIn_apply, degIn_apply, Finset.filter_union,
    Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
/-- Number of edges of `G` with both endpoints in `S`, denoted $e(S) = e(G[S])$. -/
def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ := (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card
/-- Definitional unfolding of `inducedEdgeCount`. -/
lemma inducedEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card := by rfl
/-- `inducedEdgeCount` on `Finset.univ` equals `G.edgeFinset.card`. -/
@[simp] lemma inducedEdgeCount_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  rw [inducedEdgeCount_def, Finset.filter_true_of_mem (fun _ _ x _ ↦ Finset.mem_univ x)]
/-- `inducedEdgeCount G S` coincides with `(G.induce (S : Set V)).edgeFinset.card`. -/
theorem inducedEdgeCount_eq_card_edgeFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [Fintype (S : Set V)] [DecidableRel (G.induce (S : Set V)).Adj] :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  rw [inducedEdgeCount_def]; refine Eq.symm (Finset.card_bij (fun e _ ↦ e.map Subtype.val)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_))
  · induction e using Sym2.ind with | _ a b
    rw [Finset.mem_filter, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
    exact ⟨mem_edgeFinset.mp he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ a.2) (· ▸ b.2)⟩
  · induction e using Sym2.ind with | _ a b
    rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩),
      mem_edgeFinset.mpr he.1, rfl⟩
/-- Handshaking identity on an induced subset: `2 * e(S) = ∑ v ∈ S, d_S(v)`. -/
theorem two_mul_inducedEdgeCount_eq_sum_degIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ v ∈ S, degIn G S v := by
  classical
  rw [inducedEdgeCount_eq_card_edgeFinset_induce G S,
    ← sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  have hdeg : ∀ x : (S : Set V), (G.induce (S : Set V)).degree x = degIn G S x.1 := fun x ↦ by
    rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree x, degIn_apply]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, ((G.induce _).mem_neighborFinset x y).mp hy⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
        ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
          ((G.induce _).mem_neighborFinset x _).mpr (Finset.mem_filter.mp hw).2, rfl⟩
  simp_rw [hdeg]; exact Finset.sum_coe_sort S (fun v ↦ degIn G S v)
/-- Number of ordered cross edges between `S` and `T`, denoted $e(S, T)$ when disjoint. -/
def crossEdgeCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card
/-- Definitional unfolding of `crossEdgeCount`. -/
lemma crossEdgeCount_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdgeCount G S T = ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card := by rfl
/-- Symmetry `e(S, T) = e(T, S)` of `crossEdgeCount`. -/
theorem crossEdgeCount_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : crossEdgeCount G S T = crossEdgeCount G T S := by
  rw [crossEdgeCount_def, crossEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, ?_, p.swap_swap⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).symm, (Finset.mem_filter.mp hp).2.symm⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).symm, (Finset.mem_filter.mp hp).2.symm⟩
/-- Left degree-sum expansion `e(S, T) = ∑ u ∈ S, d_T(u)`. -/
theorem crossEdgeCount_eq_sum_degIn_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : crossEdgeCount G S T = ∑ u ∈ S, degIn G T u := by
  rw [crossEdgeCount_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter (G.Adj u) T).symm
/-- Right degree-sum expansion `e(S, T) = ∑ v ∈ T, d_S(v)`. -/
theorem crossEdgeCount_eq_sum_degIn_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : crossEdgeCount G S T = ∑ v ∈ T, degIn G S v := by
  rw [crossEdgeCount_comm, crossEdgeCount_eq_sum_degIn_left]
/-- Diagonal evaluation `crossEdgeCount G S S = 2 * inducedEdgeCount G S`. -/
theorem crossEdgeCount_self_eq_two_mul_inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdgeCount G S S = 2 * inducedEdgeCount G S := by
  rw [crossEdgeCount_eq_sum_degIn_left, two_mul_inducedEdgeCount_eq_sum_degIn]
/-- Additivity of `crossEdgeCount` in a disjoint union on the left. -/
theorem crossEdgeCount_union_left {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) (T : Finset V) :
    crossEdgeCount G (S₁ ∪ S₂) T = crossEdgeCount G S₁ T + crossEdgeCount G S₂ T := by
  rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_union h, ← crossEdgeCount_eq_sum_degIn_left,
    ← crossEdgeCount_eq_sum_degIn_left]
/-- Additivity of `crossEdgeCount` in a disjoint union on the right. -/
theorem crossEdgeCount_union_right {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    crossEdgeCount G S (T₁ ∪ T₂) = crossEdgeCount G S T₁ + crossEdgeCount G S T₂ := by
  rw [crossEdgeCount_comm, crossEdgeCount_union_left G h, crossEdgeCount_comm G T₁,
    crossEdgeCount_comm G T₂]
/-- Vertex-neighborhood edge partition `e(G) = |X| + e(X) + e(X, Y) + e(Y)`. -/
theorem card_edgeFinset_eq_neighborhood_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    G.edgeFinset.card =
      X.card + inducedEdgeCount G X + crossEdgeCount G X Y + inducedEdgeCount G Y := by
  intro X Y; apply Nat.mul_left_cancel (by omega : 0 < 2)
  have hdisj_uX : Disjoint ({u} : Finset V) X :=
    Finset.disjoint_singleton_left.mpr (G.notMem_neighborFinset_self u)
  have huniv : ({u} ∪ X) ∪ Y = (Finset.univ : Finset V) := by
    rw [Finset.singleton_union, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hdisj_uX_Y : Disjoint ({u} ∪ X) Y := Finset.singleton_union u X ▸ Finset.disjoint_sdiff
  have htot : 2 * G.edgeFinset.card = crossEdgeCount G Finset.univ Finset.univ := by
    rw [crossEdgeCount_self_eq_two_mul_inducedEdgeCount, inducedEdgeCount_univ]
  have huu : crossEdgeCount G {u} {u} = 0 := by rw [crossEdgeCount_eq_sum_degIn_left]; simp
  have huX : crossEdgeCount G {u} X = X.card := by
    rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_apply,
      Finset.filter_true_of_mem (fun w hw ↦ (G.mem_neighborFinset u w).mp hw)]
  have huY : crossEdgeCount G {u} Y = 0 := by
    rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_apply,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw hadj ↦ (Finset.mem_sdiff.mp hw).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hadj))
  rw [htot, ← huniv, crossEdgeCount_union_left G hdisj_uX_Y,
    crossEdgeCount_union_right G ({u} ∪ X) hdisj_uX_Y, crossEdgeCount_union_right G Y hdisj_uX_Y,
    crossEdgeCount_union_left G hdisj_uX, crossEdgeCount_union_left G hdisj_uX,
    crossEdgeCount_union_right G {u} hdisj_uX, crossEdgeCount_union_right G X hdisj_uX,
    crossEdgeCount_union_right G Y hdisj_uX, huu, huX, (crossEdgeCount_comm G X {u}).trans huX,
    huY, (crossEdgeCount_comm G Y {u}).trans huY, crossEdgeCount_self_eq_two_mul_inducedEdgeCount,
    crossEdgeCount_self_eq_two_mul_inducedEdgeCount, crossEdgeCount_comm G Y X]; omega

/-! ### 2. Cut Vertices, Avoiding Paths, and Cut-Vertex Edge Rotation -/

/-- Cut vertex predicate: `G` is connected and `G - v` has two mutually unreachable vertices. -/
def IsCutVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  G.Connected ∧ ∃ a b : {z : V | z ≠ v}, ¬ (G.induce {z : V | z ≠ v}).Reachable a b
/-- Definitional unfolding of `IsCutVertex`. -/
lemma isCutVertex_def {V : Type*} (G : SimpleGraph V) (v : V) : IsCutVertex G v =
    (G.Connected ∧ ∃ a b : {z : V | z ≠ v}, ¬ (G.induce {z : V | z ≠ v}).Reachable a b) := by rfl
/-- Characterization of `IsCutVertex`. -/
@[simp, grind =] lemma isCutVertex_iff {V : Type*} {G : SimpleGraph V} {v : V} : IsCutVertex G v ↔
    G.Connected ∧ ∃ a b : {z : V | z ≠ v}, ¬ (G.induce {z : V | z ≠ v}).Reachable a b := by rfl

/-- On any connected graph with `∃ x, x ≠ v`, `IsCutVertex G v ↔ ¬ (G - v).Connected`. -/
theorem isCutVertex_iff_not_connected_induce {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (hne : ∃ x : V, x ≠ v) :
    IsCutVertex G v ↔ ¬ (G.induce {z : V | z ≠ v}).Connected := by
  obtain ⟨x, hx⟩ := hne; have : Nonempty {z : V | z ≠ v} := ⟨⟨x, hx⟩⟩; rw [isCutVertex_iff]
  exact ⟨fun ⟨_, a, b, hab⟩ hc ↦ hab (hc a b),
    fun hnot ↦ ⟨hG, by by_contra! hall; exact hnot ⟨hall⟩⟩⟩

/-- **Path characterization of cut vertices** (Section 2, lines 180–182). -/
theorem isCutVertex_iff_exists_every_path_mem {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    IsCutVertex G v ↔ ∃ u w : V, u ≠ v ∧ w ≠ v ∧ (∃ p : G.Walk u w, p.IsPath) ∧
      ∀ p : G.Walk u w, p.IsPath → v ∈ p.support := by
  classical
  refine ⟨fun ⟨_, ⟨u, hu⟩, ⟨w, hw⟩, hnr⟩ ↦ ?_, fun ⟨u, w, hu, hw, _, hall⟩ ↦ ⟨hG, ?_⟩⟩
  · obtain ⟨q⟩ := hG u w; refine ⟨u, w, hu, hw, ⟨q.bypass, q.bypass_isPath⟩, fun p _ ↦ ?_⟩
    by_contra hnot; exact hnr ⟨p.induce {z : V | z ≠ v} fun z hz heq ↦ hnot (heq ▸ hz)⟩
  · refine ⟨⟨u, hu⟩, ⟨w, hw⟩, fun ⟨q⟩ ↦ ?_⟩
    let φ : G.induce {z : V | z ≠ v} →g G := (Embedding.induce {z : V | z ≠ v}).toHom
    rcases List.mem_map.mp (Walk.support_map φ q ▸ (q.map φ).support_bypass_sublist_support.subset
      (hall (q.map φ).bypass (q.map φ).bypass_isPath)) with ⟨⟨z, hz⟩, _, hzv⟩; exact hz hzv

/-- If `G` is connected and `¬ IsCutVertex G v`, any `a, b ≠ v` admit a path avoiding `v`. -/
theorem exists_path_avoiding_of_not_isCutVertex {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v a b : V} (hcut : ¬ IsCutVertex G v) (ha : a ≠ v) (hb : b ≠ v) :
    ∃ p : G.Walk a b, p.IsPath ∧ v ∉ p.support := by
  classical
  have hreach : (G.induce {z : V | z ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    by_contra hnr; exact hcut ⟨hG, ⟨a, ha⟩, ⟨b, hb⟩, hnr⟩
  obtain ⟨q⟩ := hreach
  let φ : G.induce {z : V | z ≠ v} →g G := (Embedding.induce {z : V | z ≠ v}).toHom
  refine ⟨(q.map φ).bypass, (q.map φ).bypass_isPath, fun hv_mem ↦ ?_⟩
  rcases List.mem_map.mp (Walk.support_map φ q ▸
    (q.map φ).support_bypass_sublist_support.subset hv_mem) with ⟨⟨z, hz⟩, _, hzv⟩; exact hz hzv

/-- Component `H` of `G - v` avoiding `u` and `v` with nonempty `N_G(v) ∩ H`. -/
theorem exists_component_avoiding_of_isCutVertex {V : Type*} {G : SimpleGraph V}
    {u v : V} (hcut : IsCutVertex G v) (huv : u ≠ v) :
    ∃ H : Set V, H.Nonempty ∧ u ∉ H ∧ v ∉ H ∧
      (∀ ⦃x y : V⦄, x ∈ H → G.Adj x y → y ∈ H ∨ y = v) ∧ (H ∩ G.neighborSet v).Nonempty := by
  classical
  rcases hcut with ⟨hG, a, b, hab⟩; let G_del := G.induce {z : V | z ≠ v}
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : {z : V | z ≠ v}, ¬ G_del.Reachable ⟨u, huv⟩ w₀ :=
    if hua : G_del.Reachable ⟨u, huv⟩ a then ⟨b, fun hub ↦ hab (hua.symm.trans hub)⟩ else ⟨a, hua⟩
  let H : Set V := {z : V | ∃ hz : z ≠ v, G_del.Reachable w₀ ⟨z, hz⟩}
  have hw₀H : w₀.1 ∈ H := ⟨w₀.2, Reachable.refl w₀⟩
  have huH : u ∉ H := fun ⟨_, hr⟩ ↦ hw₀ hr.symm
  have hclosed : ∀ ⦃x y : V⦄, x ∈ H → G.Adj x y → y ∈ H ∨ y = v := fun _ y ⟨_, hrx⟩ hadj ↦
    if hyv : y = v then Or.inr hyv else Or.inl ⟨hyv, hrx.trans (Adj.reachable (G := G_del) hadj)⟩
  obtain ⟨p⟩ := hG u w₀.1
  obtain ⟨d, _, hd_fst, hd_snd⟩ := p.exists_boundary_dart Hᶜ huH (fun hnH ↦ hnH hw₀H)
  have hd_inH : d.snd ∈ H := by simpa using hd_snd
  exact ⟨H, ⟨w₀.1, hw₀H⟩, huH, fun ⟨hv, _⟩ ↦ hv rfl, hclosed,
    ⟨d.snd, hd_inH, (hclosed hd_inH d.adj.symm).resolve_left hd_fst ▸ d.adj⟩⟩

private noncomputable def rotateEdgesCutRightIso {V : Type*} (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) {H : Set V} (huH : u ∉ H) (hvH : v ∉ H)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ H → G.Adj x y → y ∈ H ∨ y = v) :
    (G.rotateEdges u v H).induce (insert u H) ≃g G.induce (insert v H) := by
  classical
  have hnot_uH : ∀ {z : V}, z ∈ H → ¬ G.Adj u z := fun hz hadj ↦
    (hclosed hz hadj.symm).elim huH huv
  refine {
    toFun := fun ⟨x, hx⟩ ↦
      if hxu : x = u then ⟨v, Or.inl rfl⟩ else ⟨x, Or.inr (hx.resolve_left hxu)⟩
    invFun := fun ⟨y, hy⟩ ↦
      if hyv : y = v then ⟨u, Or.inl rfl⟩ else ⟨y, Or.inr (hy.resolve_left hyv)⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu, show x ≠ v from fun h ↦ hvH (h ▸ hx.resolve_left hxu)]
    right_inv := fun ⟨y, hy⟩ ↦ by
      by_cases hyv : y = v
      · subst hyv; simp
      · simp [hyv, show y ≠ u from fun h ↦ huH (h ▸ hy.resolve_left hyv)]
    map_rel_iff' := ?_ }
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩; by_cases h1 : x₁ = u <;> by_cases h2 : x₂ = u
  · subst h1; subst h2; simp
  · subst h1; have hx₂H : x₂ ∈ H := hx₂.resolve_left h2
    simp only [Equiv.coe_fn_mk, ↓reduceDIte, h2, induce_adj, rotateEdges_adj]
    exact ⟨fun hadj ↦ Or.inr (Or.inl ⟨trivial, hx₂H, hadj, h2, hnot_uH hx₂H⟩),
      fun h ↦ h.elim (fun ha ↦ absurd ha.1 (hnot_uH hx₂H))
        fun h' ↦ h'.elim (·.2.2.1) fun hf ↦ False.elim hf.1⟩
  · subst h2; have hx₁H : x₁ ∈ H := hx₁.resolve_left h1
    simp only [Equiv.coe_fn_mk, h1, ↓reduceDIte, induce_adj, rotateEdges_adj]
    exact ⟨fun hadj ↦ Or.inr (Or.inr ⟨trivial, hx₁H, hadj.symm, h1, hnot_uH hx₁H⟩),
      fun h ↦ h.elim (fun ha ↦ absurd ha.1.symm (hnot_uH hx₁H))
        fun h' ↦ h'.elim (fun hf ↦ False.elim hf.1) (·.2.2.1.symm)⟩
  · simp [h1, h2, show x₁ ≠ v from fun h ↦ hvH (h ▸ hx₁.resolve_left h1),
      show x₂ ≠ v from fun h ↦ hvH (h ▸ hx₂.resolve_left h2), rotateEdges_adj]

/-- Rotating edges between `v` and component `H` of `G - v` (`u, v ∉ H`) to `u` splits `G'` at `u`
into `G[Hᶜ]` and `G[{v} ∪ H]`, preserving `DCC`-freeness and `DCC₁`-freeness. -/
theorem rotateEdges_cutVertex_split {V : Type*} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {H : Set V} (huH : u ∉ H) (hvH : v ∉ H)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ H → G.Adj x y → y ∈ H ∨ y = v) :
    let G' := G.rotateEdges u v H
    G'.induce Hᶜ = G.induce Hᶜ ∧ Nonempty (G'.induce (insert u H) ≃g G.induce (insert v H)) ∧
      (HasDoublyChordedCycle G' → HasDoublyChordedCycle G) ∧ (HasDCC1 G' → HasDCC1 G) := by
  intro G'
  have hnot_uH : ∀ {z : V}, z ∈ H → ¬ G.Adj u z := fun hz hadj ↦
    (hclosed hz hadj.symm).elim huH huv
  have hinter : (Hᶜ ∩ insert u H).Subsingleton := fun x ⟨hxC, hxI⟩ y ⟨hyC, hyI⟩ ↦
    (hxI.resolve_right hxC).trans (hyI.resolve_right hyC).symm
  have hsep : ∀ ⦃x y : V⦄, G'.Adj x y →
      (x ∈ Hᶜ ∧ y ∈ Hᶜ) ∨ (x ∈ insert u H ∧ y ∈ insert u H) := fun x y hadj ↦ by
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · exact Or.inr ⟨Or.inr hxH, Or.inr hyH⟩
    · rw [rotateEdges_adj] at hadj; rcases hadj with ⟨hxy, hndel⟩ | ⟨hxu, _⟩ | ⟨hyu, _⟩
      · have hyv : y = v := (hclosed hxH hxy).resolve_left hyH
        exact absurd (Or.inr ⟨hyv, hxH, hyv ▸ hxy.symm, fun h ↦ huH (h ▸ hxH), hnot_uH hxH⟩) hndel
      · exact absurd (hxu ▸ hxH) huH
      · exact Or.inr ⟨Or.inr hxH, Or.inl hyu⟩
    · rw [rotateEdges_adj] at hadj; rcases hadj with ⟨hxy, hndel⟩ | ⟨hxu, _⟩ | ⟨hyu, _⟩
      · have hxv : x = v := (hclosed hyH hxy.symm).resolve_left hxH
        exact absurd (Or.inl ⟨hxv, hyH, hxv ▸ hxy, fun h ↦ huH (h ▸ hyH), hnot_uH hyH⟩) hndel
      · exact Or.inr ⟨Or.inl hxu, Or.inr hyH⟩
      · exact absurd (hyu ▸ hyH) huH
    · exact Or.inl ⟨hxH, hyH⟩
  have hindC : G'.induce Hᶜ = G.induce Hᶜ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩; change G'.Adj x y ↔ G.Adj x y; rw [rotateEdges_adj]
    exact ⟨fun h ↦ h.elim (·.1) fun h' ↦ h'.elim (fun h1 ↦ absurd h1.2.1 hy)
        fun h2 ↦ absurd h2.2.1 hx,
      fun h ↦ Or.inl ⟨h, fun h' ↦ h'.elim (fun h1 ↦ hy h1.2.1) (fun h2 ↦ hx h2.2.1)⟩⟩
  let isoR := rotateEdgesCutRightIso G huv huH hvH hclosed
  refine ⟨hindC, ⟨isoR⟩, fun hDCC ↦ ?_, fun hDCC1 ↦ ?_⟩
  · rcases (hasDoublyChordedCycle_iff_of_subsingleton_inter hinter hsep).mp hDCC with hL | hR
    · rw [hindC] at hL; exact hL.of_embedding (.induce Hᶜ)
    · exact ((Iso.hasDoublyChordedCycle_iff isoR).mp hR).of_embedding (.induce (insert v H))
  · rcases (hasDCC1_iff_of_subsingleton_inter hinter hsep).mp hDCC1 with hL | hR
    · rw [hindC] at hL; exact hL.of_embedding (.induce Hᶜ)
    · exact ((Iso.hasDCC1_iff isoR).mp hR).of_embedding (.induce (insert v H))

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

/-- **Cut-vertex spectral perturbation** (Claims 3.1 `\label{3cut}` and 4.1 `\label{cut}`). -/
theorem exists_rotateEdges_of_isCutVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hcut : IsCutVertex G v) (huv : u ≠ v) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvu : x v ≤ x u) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      (HasDoublyChordedCycle G' → HasDoublyChordedCycle G) ∧ (HasDCC1 G' → HasDCC1 G) ∧
        G.adjSpectralRadius < G'.adjSpectralRadius := by
  classical
  obtain ⟨H, _, huH, hvH, hclosed, hN_ne⟩ := exists_component_avoiding_of_isCutVertex hcut huv
  obtain ⟨_, _, hDCC, hDCC1⟩ := rotateEdges_cutVertex_split huv huH hvH hclosed
  let T : Set V := H ∩ G.neighborSet v
  have hT_sub : T ⊆ G.neighborSet v \ insert u (G.neighborSet u) := fun z ⟨hzH, hzv⟩ ↦
    ⟨hzv, fun hmem ↦ hmem.elim (fun hzu ↦ huH (hzu ▸ hzH))
      fun hzu ↦ (hclosed hzH hzu.symm).elim huH huv⟩
  have hiff : ∀ (z : V) (P : Prop), (z ∈ T ∧ G.Adj v z ∧ P) ↔ (z ∈ H ∧ G.Adj v z ∧ P) :=
    fun _ _ ↦ ⟨fun ⟨⟨h1, _⟩, h2, hP⟩ ↦ ⟨h1, h2, hP⟩, fun ⟨h1, h2, hP⟩ ↦ ⟨⟨h1, h2⟩, h2, hP⟩⟩
  have hrot_eq : G.rotateEdges u v H = G.rotateEdges u v T := by
    ext a b; simp only [rotateEdges_adj, hiff]
  have hlt := SimpleGraph.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hvu hT_sub hN_ne
  rw [← adjSpectralRadius_congr_graph hrot_eq] at hlt
  exact ⟨G.rotateEdges u v H, inferInstance, hDCC, hDCC1, hlt⟩

/-! ### 3. Edge Addition, Perron Vector, Edge Rotation, and Walk-Length-2 Identity -/

/-- **Lemma 2.1**: edge addition strictly increases `adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_add_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] (hconn : (G ⊔ SimpleGraph.edge u v).Connected) :
    G.adjSpectralRadius < (G ⊔ SimpleGraph.edge u v).adjSpectralRadius := by
  refine hconn.adjSpectralRadius_lt_of_lt_right (lt_of_le_of_ne le_sup_left fun heq ↦ hadj ?_)
  have hsup : (G ⊔ SimpleGraph.edge u v).Adj u v := Or.inr (by simp [SimpleGraph.edge_adj, huv])
  rwa [← heq] at hsup
/-- Pointwise adjacency-eigenvector equation `ρ * x u = ∑ v ∈ G.neighborFinset u, x v`. -/
theorem adjMatrix_mulVec_eq_smul_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} {ρ : ℝ} (hx : G.adjMatrix ℝ *ᵥ x = ρ • x) (u : V) :
    ρ * x u = ∑ v ∈ G.neighborFinset u, x v := by
  have h := congrFun hx u
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm
/-- Perron vector existence on a connected finite graph `G`. -/
theorem exists_perron_vector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      ∀ u, G.adjSpectralRadius * x u = ∑ v ∈ G.neighborFinset u, x v := by
  obtain ⟨x, hx_pos, hx_unit, hx_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  exact ⟨x, hx_pos, hx_unit, hx_eig, adjMatrix_mulVec_eq_smul_apply hx_eig⟩
/-- Existence of the Perron vector `x` together with a vertex `u` maximizing `x`. -/
theorem exists_max_perron_vector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ (x : V → ℝ) (u : V), (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      (∀ w, G.adjSpectralRadius * x w = ∑ v ∈ G.neighborFinset w, x v) ∧ ∀ v, x v ≤ x u := by
  obtain ⟨x, hx_pos, hx_unit, hx_eig, hx_sum⟩ := exists_perron_vector hG
  have : Nonempty V := hG.nonempty
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  exact ⟨x, u, hx_pos, hx_unit, hx_eig, hx_sum, fun v ↦ hu_max v (Finset.mem_univ v)⟩
/-- **Lemma 2.2 (`\label{perron}`, single-edge form)**. -/
theorem adjSpectralRadius_lt_rotateEdges_singleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} {hdec : DecidableRel (G.rotateEdges u v {w}).Adj}
    {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (huw : ¬ G.Adj u w) (hvw : G.Adj v w) (hne : u ≠ w) (hvu : x v ≤ x u) :
    G.adjSpectralRadius < (G.rotateEdges u v {w}).adjSpectralRadius := by
  let := hdec
  refine SimpleGraph.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hvu ?_ ⟨w, rfl⟩
  rintro z rfl; exact ⟨hvw, fun h ↦ (Set.mem_insert_iff.mp h).elim (fun hwu ↦ hne hwu.symm) huw⟩
/-- **Lemma 2.2 (`\label{perron}`, set-rotation form, lines 201–202)**. -/
theorem adjSpectralRadius_lt_rotateEdges_finset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {N : Finset V}
    {hdec : DecidableRel (G.rotateEdges u v (N : Set V)).Adj} {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hN : N ⊆ G.neighborFinset v \ insert u (G.neighborFinset u)) (hN_ne : N.Nonempty)
    (hvu : x v ≤ x u) :
    G.adjSpectralRadius < (G.rotateEdges u v (N : Set V)).adjSpectralRadius := by
  let := hdec
  refine SimpleGraph.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hvu (fun w hw ↦ ?_)
    (by exact_mod_cast hN_ne)
  have hmem := hN hw
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, mem_neighborFinset, not_or] at hmem
  exact ⟨hmem.1, fun h ↦ (Set.mem_insert_iff.mp h).elim hmem.2.1 hmem.2.2⟩
/-- **Walk-length-2 eigenvector identity `\eqref{ruu}`** (Section 2, lines 206–208). -/
theorem adjSpectralRadius_sq_mul_eq_sum_degIn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {ρ : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = ρ • x) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ρ ^ 2 * x u = (G.degree u : ℝ) * x u + (∑ v ∈ X, (degIn G X v : ℝ) * x v) +
      (∑ v ∈ Y, (degIn G X v : ℝ) * x v) := by
  intro X Y; have hrow := adjMatrix_mulVec_eq_smul_apply hx
  have hstep1 : ρ ^ 2 * x u = ∑ w ∈ X, ∑ v ∈ G.neighborFinset w, x v := by
    rw [sq, mul_assoc, hrow u, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ hrow w
  have hstep2 : (∑ w ∈ X, ∑ v ∈ G.neighborFinset w, x v) = ∑ v : V, (degIn G X v : ℝ) * x v := by
    have hinner : ∀ w : V, (∑ v ∈ G.neighborFinset w, x v) =
        ∑ v : V, if G.Adj w v then x v else 0 := fun w ↦ by
      rw [← Finset.sum_filter]; congr 1; ext v; simp [mem_neighborFinset]
    simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdeg : (degIn G X v : ℝ) = ∑ w ∈ X, if G.Adj w v then (1 : ℝ) else 0 := by
      rw [degIn_apply, Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : G.Adj v w
      · simp [h, h.symm]
      · simp [h, show ¬ G.Adj w v from fun hwv ↦ h hwv.symm]
    rw [hdeg, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hdeg_u : degIn G X u = G.degree u := by
    rw [degIn_apply, Finset.filter_true_of_mem (fun w hw ↦ (G.mem_neighborFinset u w).mp hw),
      G.card_neighborFinset_eq_degree u]
  rw [hstep1, hstep2, ← Finset.union_sdiff_of_subset (Finset.subset_univ (insert u X)),
    Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert (G.notMem_neighborFinset_self u),
    hdeg_u, add_assoc]
/-- Shifted walk-length-2 identity `(ρ ^ 2 - ρ) * x u` (`\eqref{3eq}`). -/
theorem adjSpectralRadius_sq_sub_mul_eq_sum_degIn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {ρ : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = ρ • x) (u : V) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    (ρ ^ 2 - ρ) * x u = (G.degree u : ℝ) * x u + (∑ v ∈ X, ((degIn G X v : ℝ) - 1) * x v) +
      (∑ v ∈ Y, (degIn G X v : ℝ) * x v) := by
  intro X Y
  have hsub : (∑ v ∈ X, ((degIn G X v : ℝ) - 1) * x v) =
      (∑ v ∈ X, (degIn G X v : ℝ) * x v) - ∑ v ∈ X, x v := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sub_mul, adjSpectralRadius_sq_mul_eq_sum_degIn hx u,
    adjMatrix_mulVec_eq_smul_apply hx u, hsub]; ring
/-- Upper bound `ρ ^ 2 ≤ |X| + 2 * e(X) + e(X, Y)` at a maximizing vertex `u` (`\eqref{eqqq}`). -/
theorem adjSpectralRadius_sq_le_neighborhood_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {ρ : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = ρ • x) {u : V} (hxu : 0 < x u) (hx_max : ∀ v, x v ≤ x u) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    ρ ^ 2 ≤ (X.card : ℝ) + 2 * (inducedEdgeCount G X : ℝ) + (crossEdgeCount G X Y : ℝ) := by
  intro X Y; have hsq := adjSpectralRadius_sq_mul_eq_sum_degIn hx u
  have hX_le : (∑ v ∈ X, (degIn G X v : ℝ) * x v) ≤ (2 * (inducedEdgeCount G X : ℝ)) * x u := by
    rw [show 2 * (inducedEdgeCount G X : ℝ) = ∑ v ∈ X, (degIn G X v : ℝ) by
      exact_mod_cast two_mul_inducedEdgeCount_eq_sum_degIn G X, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hx_max v) (Nat.cast_nonneg _)
  have hY_le : (∑ v ∈ Y, (degIn G X v : ℝ) * x v) ≤ (crossEdgeCount G X Y : ℝ) * x u := by
    rw [show (crossEdgeCount G X Y : ℝ) = ∑ v ∈ Y, (degIn G X v : ℝ) by
      exact_mod_cast crossEdgeCount_eq_sum_degIn_right G X Y, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hx_max v) (Nat.cast_nonneg _)
  have hdeg : (G.degree u : ℝ) = (X.card : ℝ) := by
    exact_mod_cast (G.card_neighborFinset_eq_degree u).symm
  nlinarith

/-! ### 4. Equitable Quotient Matrices and Polynomial Root Bounds -/

/-- **Lemma 2.3**: equitable quotient root inclusion and `adjSpectralRadius`. -/
theorem equitableQuotient_isRoot_and_adjSpectralRadius
    {V k : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype k] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {B : Matrix k k ℝ}
    (hπ : Function.Surjective π) (h : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) :
    (∀ μ : ℝ, B.charpoly.IsRoot μ → (G.adjMatrix ℝ).charpoly.IsRoot μ) ∧
      IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.adjSpectralRadius ∧
      G.adjSpectralRadius = sSup {μ : ℝ | B.charpoly.IsRoot μ} := by
  have hA : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hA_nn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hgreat := h.isGreatest_isRoot_charpoly_maxEigenvalue hπ hA hA_nn
  rw [← G.adjSpectralRadius_eq_maxEigenvalue] at hgreat
  exact ⟨fun _ hμ ↦ h.isRoot_charpoly hπ hμ, hgreat, hgreat.csSup_eq.symm⟩

/-- If `ρ` is the greatest real root of `p` and `0 < p.eval x` for all `x ≥ b`, then `ρ < b`. -/
theorem lt_of_isGreatest_isRoot_of_forall_ge_eval_pos {p : ℝ[X]} {ρ b : ℝ}
    (hgreat : IsGreatest {μ : ℝ | p.IsRoot μ} ρ) (hpos : ∀ x : ℝ, b ≤ x → 0 < p.eval x) :
    ρ < b := by by_contra! hle; exact (hpos ρ hle).ne' hgreat.1.eq_zero
/-- Greatest-root upper bound from `0 < p.eval b` and nonnegative derivative on `[b, ∞)`. -/
theorem lt_of_isGreatest_isRoot_of_deriv_nonneg {p : ℝ[X]} {ρ b : ℝ}
    (hgreat : IsGreatest {μ : ℝ | p.IsRoot μ} ρ) (hb : 0 < p.eval b)
    (hderiv : ∀ x : ℝ, b ≤ x → 0 ≤ p.derivative.eval x) : ρ < b := by
  have hmono : MonotoneOn (fun x : ℝ ↦ p.eval x) (Set.Ici b) :=
    monotoneOn_of_deriv_nonneg (convex_Ici b) p.continuous.continuousOn
      p.differentiable.differentiableOn fun x hx ↦ by
        rw [Polynomial.deriv]; exact hderiv x (interior_subset hx)
  exact lt_of_isGreatest_isRoot_of_forall_ge_eval_pos hgreat fun x hx ↦
    lt_of_lt_of_le hb (hmono (Set.mem_Ici.mpr le_rfl) hx hx)
/-- Greatest-root lower bound from `p.eval a < 0` and `0 ≤ p.eval c` for some `c ≥ a`. -/
theorem gt_of_isGreatest_isRoot_of_eval_neg_of_eval_nonneg {p : ℝ[X]} {ρ a c : ℝ}
    (hgreat : IsGreatest {μ : ℝ | p.IsRoot μ} ρ) (hac : a ≤ c)
    (ha : p.eval a < 0) (hc : 0 ≤ p.eval c) : a < ρ := by
  obtain ⟨r, ⟨hr_lo, _⟩, hr_eq⟩ := intermediate_value_Icc hac p.continuous.continuousOn ⟨ha.le, hc⟩
  exact lt_of_lt_of_le (lt_of_le_of_ne hr_lo fun heq ↦ by linarith [heq ▸ hr_eq]) (hgreat.2 hr_eq)

/-- Greatest-root lower bound from `p.eval a < 0` for monic `p : ℝ[X]`. -/
theorem gt_of_isGreatest_isRoot_of_eval_neg {p : ℝ[X]} {ρ a : ℝ}
    (hgreat : IsGreatest {μ : ℝ | p.IsRoot μ} ρ) (hp : p.Monic) (ha : p.eval a < 0) : a < ρ := by
  by_cases hd : p.natDegree = 0
  · rw [p.eval_eq_sum_range, hd, Finset.sum_range_one, pow_zero, mul_one, ← hd,
      ← Polynomial.leadingCoeff, hp.leadingCoeff] at ha; norm_num at ha
  · have hd_pos : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hd
    let S : ℝ := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|; let M : ℝ := max (max a 1) (S + 1)
    have hM1 : 1 ≤ M := (le_max_right a 1).trans (le_max_left _ _)
    have hM_nn : 0 ≤ M := zero_le_one.trans hM1
    have hsum_le : |∑ i ∈ Finset.range p.natDegree, p.coeff i * M ^ i| ≤
        S * M ^ (p.natDegree - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_; rw [abs_mul, abs_of_nonneg (pow_nonneg hM_nn i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
    have heval_M : 0 ≤ p.eval M := by
      rw [p.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
      have hpow : M * M ^ (p.natDegree - 1) = M ^ p.natDegree := by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      nlinarith [le_max_right (max a 1) (S + 1), pow_nonneg hM_nn (p.natDegree - 1),
        neg_abs_le (∑ i ∈ Finset.range p.natDegree, p.coeff i * M ^ i)]
    exact gt_of_isGreatest_isRoot_of_eval_neg_of_eval_nonneg hgreat
      ((le_max_left a 1).trans (le_max_left _ _)) ha heval_M
/-- Equitable-quotient upper bound from positivity on `[b, ∞)`. -/
theorem adjSpectralRadius_lt_of_equitableQuotient_eval_pos
    {V k : Type*} [Fintype V] [Nonempty V] [Fintype k] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {B : Matrix k k ℝ}
    (hπ : Function.Surjective π) (h : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ))
    {b : ℝ} (hpos : ∀ x : ℝ, b ≤ x → 0 < B.charpoly.eval x) : G.adjSpectralRadius < b := by
  classical
  exact lt_of_isGreatest_isRoot_of_forall_ge_eval_pos
    (equitableQuotient_isRoot_and_adjSpectralRadius hπ h).2.1 hpos
/-- Equitable-quotient upper bound from `0 < B.charpoly.eval b` and nonnegative derivative. -/
theorem adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv
    {V k : Type*} [Fintype V] [Nonempty V] [Fintype k] [DecidableEq k]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {B : Matrix k k ℝ}
    (hπ : Function.Surjective π) (h : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) {b : ℝ}
    (hb : 0 < B.charpoly.eval b) (hderiv : ∀ x : ℝ, b ≤ x → 0 ≤ B.charpoly.derivative.eval x) :
    G.adjSpectralRadius < b := by
  classical
  exact lt_of_isGreatest_isRoot_of_deriv_nonneg
    (equitableQuotient_isRoot_and_adjSpectralRadius hπ h).2.1 hb hderiv

/-! ### 5. Spectral Radii of `K_{1,1,n-2}` and `K_{3,n-3}` (Lemma 2.7 `\label{comp}`) -/

/-- **Lemma 2.7 (`\label{comp}`, part 1)**: `ρ(K_{1,1,n-2}) = dccSpectralBound n` for `3 ≤ n`. -/
theorem adjSpectralRadius_graphK11 {n : ℕ} (hn : 3 ≤ n) :
    (graphK11 n).adjSpectralRadius = dccSpectralBound n := by
  have : Nonempty (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) := ⟨⟨0, ⟨0, by simp⟩⟩⟩
  let π : (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) → Fin 2 := fun u ↦ if u.1 = 2 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, ((n - 2 : ℕ) : ℝ)], ![2, 0]]
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · exact ⟨⟨0, ⟨0, by simp⟩⟩, rfl⟩
    · exact ⟨⟨2, ⟨0, by dsimp; omega⟩⟩, rfl⟩
  have hEq : Matrix.IsEquitablePartition π B ((graphK11 n).adjMatrix ℝ) := by
    have hsum (k : Fin 3) {inst : Fintype (Fin (![1, 1, n - 2] k))} (c : ℝ) :
        (@Finset.univ (Fin (![1, 1, n - 2] k)) inst).sum (fun _ ↦ c) =
          (![1, 1, n - 2] k : ℝ) * c := by
      have huniv : @Finset.univ (Fin (![1, 1, n - 2] k)) inst =
          @Finset.univ _ (Fin.fintype _) := by ext x; simp
      have hc : (@Finset.univ (Fin (![1, 1, n - 2] k)) (Fin.fintype _)).card =
          ![1, 1, n - 2] k := Fintype.card_fin _
      rw [huniv, Finset.sum_const, nsmul_eq_mul, hc]
    rintro ⟨i, ui⟩ b
    change _ = (![![1, ((n - 2 : ℕ) : ℝ)], ![2, 0]] : Fin 2 → Fin 2 → ℝ) (π ⟨i, ui⟩) b
    rw [Finset.sum_filter, Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_congr rfl fun x _ ↦
      show (if π ⟨k, x⟩ = b then (graphK11 n).adjMatrix ℝ ⟨i, ui⟩ ⟨k, x⟩ else 0) =
        if (if k = 2 then (1 : Fin 2) else 0) = b then if i ≠ k then 1 else 0 else 0 by
        simp [π, SimpleGraph.adjMatrix_apply, graphK11_adj]).trans (hsum k _)).trans ?_
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases b <;> simp [π, one_add_one_eq_two]
  have hcp : B.charpoly = X ^ 2 - X - 2 * C ((n - 2 : ℕ) : ℝ) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, B, map_ofNat]; ring
  have hgreat := (equitableQuotient_isRoot_and_adjSpectralRadius hπ hEq).2.1
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have hrad_pos : 0 < 2 * (n : ℝ) - 15 / 4 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  let s := Real.sqrt (2 * (n : ℝ) - 15 / 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 2 * (n : ℝ) - 15 / 4 := Real.sq_sqrt hrad_pos.le
  have hgreat2 : IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} (1 / 2 + s) := by
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp]
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_C, hn_cast]
      nlinarith [hs_sq]
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp] at hμ
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_C, hn_cast] at hμ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (μ - 1 / 2) ^ 2 = s ^ 2 by nlinarith [hs_sq]) with
        hpos | hneg <;> linarith
  rw [dccSpectralBound_def]; exact hgreat.unique hgreat2
/-- **Lemma 2.7 (`\label{comp}`, part 2)**: `ρ(K_{3,n-3}) = √(3 · (n - 3))` for every `n : ℕ`. -/
theorem adjSpectralRadius_graphK3 (n : ℕ) :
    (graphK3 n).adjSpectralRadius = Real.sqrt (3 * ((n - 3 : ℕ) : ℝ)) := by
  rw [adjSpectralRadius_congr_graph (graphK3_def n) (d₂ := Classical.decRel _),
    SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin]; norm_num
/-- Real subtraction form of `adjSpectralRadius_graphK3` for `3 ≤ n`. -/
theorem adjSpectralRadius_graphK3_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (graphK3 n).adjSpectralRadius = Real.sqrt (3 * ((n : ℝ) - 3)) := by
  rw [adjSpectralRadius_graphK3, Nat.cast_sub hn]; norm_num
private lemma graphK11_vs_graphK3_aux {n : ℕ} (hn : 3 ≤ n) :
    (n ≤ 9 → (graphK3 n).adjSpectralRadius < (graphK11 n).adjSpectralRadius) ∧
      (10 ≤ n → (graphK11 n).adjSpectralRadius < (graphK3 n).adjSpectralRadius) := by
  rw [adjSpectralRadius_graphK11 hn, adjSpectralRadius_graphK3_of_three_le hn, dccSpectralBound_def]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set a := Real.sqrt (2 * (n : ℝ) - 15 / 4); set b := Real.sqrt (3 * ((n : ℝ) - 3))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith); have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = 2 * (n : ℝ) - 15 / 4 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = 3 * ((n : ℝ) - 3) := Real.sq_sqrt (by linarith)
  have hid : (b - 1 / 2) ^ 2 - a ^ 2 = (n : ℝ) - 5 - b := by nlinarith [ha_sq, hb_sq]
  refine ⟨fun h9 ↦ ?_, fun h10 ↦ ?_⟩
  · have hlt_b : (n : ℝ) - 5 < b := by
      by_cases h4 : n ≤ 4
      · linarith [show (n : ℝ) ≤ 4 by exact_mod_cast h4]
      · have h5 : 5 ≤ n := by omega
        have hsq : ((n : ℝ) - 5) ^ 2 < b ^ 2 := by rw [hb_sq]; interval_cases n <;> norm_num
        by_contra! hle; nlinarith
    by_contra! hge; nlinarith
  · have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast h10
    have hgt_b : b < (n : ℝ) - 5 := by
      have hsq : b ^ 2 < ((n : ℝ) - 5) ^ 2 := by rw [hb_sq]; nlinarith
      by_contra! hle; nlinarith
    have hb_half : 1 / 2 < b := by by_contra! hle; nlinarith [hb_sq]
    by_contra! hge; nlinarith
/-- **Lemma 2.7 (`\label{comp}`, part 3)**: `ρ(K_{1,1,n-2}) < ρ(K_{3,n-3}) ↔ 10 ≤ n`. -/
theorem adjSpectralRadius_graphK11_lt_graphK3_iff {n : ℕ} (hn : 3 ≤ n) :
    (graphK11 n).adjSpectralRadius < (graphK3 n).adjSpectralRadius ↔ 10 ≤ n :=
  ⟨fun h ↦ by by_contra! h9; exact lt_asymm h ((graphK11_vs_graphK3_aux hn).1 (by omega)),
    (graphK11_vs_graphK3_aux hn).2⟩
/-- Complementary strict inequality: for `3 ≤ n`, `ρ(K_{3,n-3}) < ρ(K_{1,1,n-2}) ↔ n ≤ 9`. -/
theorem adjSpectralRadius_graphK3_lt_graphK11_iff {n : ℕ} (hn : 3 ≤ n) :
    (graphK3 n).adjSpectralRadius < (graphK11 n).adjSpectralRadius ↔ n ≤ 9 :=
  ⟨fun h ↦ by by_contra! h10; exact lt_asymm h ((graphK11_vs_graphK3_aux hn).2 (by omega)),
    (graphK11_vs_graphK3_aux hn).1⟩

/-! ### 6. Exact Spectral Bounds on `F₁ = K₂ u v K₄` and `n = 5` Errata Counterexample -/

/-- 3-cell vertex partition of `graphF1` into `{pendant}`, `{center}`, and `{3 clique vertices}`. -/
def graphF1Partition : Fin 2 ⊕ {y : Fin 4 // y ≠ 0} → Fin 3
  | .inl x => if x = 0 then 1 else 0
  | .inr _ => 2
/-- Definitional unfolding of `graphF1Partition`. -/
lemma graphF1Partition_def : graphF1Partition = fun z ↦ match z with
    | .inl x => if x = 0 then 1 else 0
    | .inr _ => 2 := by rfl
/-- The `3 × 3` equitable quotient matrix `![![0, 1, 0], ![1, 0, 3], ![0, 1, 2]]` of `graphF1`. -/
def graphF1Quotient : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 3], ![0, 1, 2]]
/-- Definitional unfolding of `graphF1Quotient`. -/
lemma graphF1Quotient_def :
    graphF1Quotient = Matrix.of ![![0, 1, 0], ![1, 0, 3], ![0, 1, 2]] := by rfl
/-- Characteristic cubic polynomial `X ^ 3 - 2 * X ^ 2 - 4 * X + 2` of `graphF1Quotient`. -/
noncomputable def graphF1Poly : ℝ[X] := X ^ 3 - 2 * X ^ 2 - 4 * X + 2
/-- Definitional unfolding of `graphF1Poly`. -/
lemma graphF1Poly_def : graphF1Poly = X ^ 3 - 2 * X ^ 2 - 4 * X + 2 := by rfl
/-- Polynomial evaluation of `graphF1Poly`. -/
@[simp] lemma eval_graphF1Poly (x : ℝ) : graphF1Poly.eval x = x ^ 3 - 2 * x ^ 2 - 4 * x + 2 := by
  rw [graphF1Poly_def]; simp
/-- `graphF1Partition` is surjective onto `Fin 3`. -/
lemma surjective_graphF1Partition : Function.Surjective graphF1Partition := fun b ↦ by
  fin_cases b
  · exact ⟨Sum.inl 1, rfl⟩
  · exact ⟨Sum.inl 0, rfl⟩
  · exact ⟨Sum.inr ⟨1, by decide⟩, rfl⟩
/-- `graphF1Partition` is an equitable partition of `graphF1` with quotient `graphF1Quotient`. -/
theorem isEquitablePartition_graphF1 :
    Matrix.IsEquitablePartition graphF1Partition graphF1Quotient (graphF1.adjMatrix ℝ) := by
  have hnat : ∀ (z : Fin 2 ⊕ {y : Fin 4 // y ≠ 0}) (b : Fin 3),
      ((Finset.univ.filter fun j ↦ graphF1Partition j = b).filter (graphF1.Adj z)).card =
        (![![0, 1, 0], ![1, 0, 3], ![0, 1, 2]] : Matrix (Fin 3) (Fin 3) ℕ)
          (graphF1Partition z) b := by decide
  intro z b; simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, hnat z b]
  generalize graphF1Partition z = a; fin_cases a <;> fin_cases b <;> simp [graphF1Quotient_def]
/-- `graphF1Quotient.charpoly` equals `X ^ 3 - 2 * X ^ 2 - 4 * X + 2`. -/
theorem charpoly_graphF1Quotient : graphF1Quotient.charpoly = graphF1Poly := by
  rw [Matrix.charpoly, Matrix.det_fin_three, graphF1Quotient_def, graphF1Poly_def]
  simp [Matrix.charmatrix, map_ofNat]; ring
/-- `graphF1.adjSpectralRadius` is the greatest real root of `X ^ 3 - 2 * X ^ 2 - 4 * X + 2`. -/
theorem isGreatest_isRoot_graphF1Poly :
    IsGreatest {μ : ℝ | graphF1Poly.IsRoot μ} graphF1.adjSpectralRadius := by
  have h := (equitableQuotient_isRoot_and_adjSpectralRadius
    surjective_graphF1Partition isEquitablePartition_graphF1).2.1
  rwa [charpoly_graphF1Quotient] at h
/-- Tight rational enclosure `30861 / 10000 < graphF1.adjSpectralRadius < 30862 / 10000`. -/
theorem graphF1_adjSpectralRadius_bounds :
    (30861 : ℝ) / 10000 < graphF1.adjSpectralRadius ∧
      graphF1.adjSpectralRadius < 30862 / 10000 := by
  have ha : graphF1Poly.eval ((30861 : ℝ) / 10000) < 0 := by rw [eval_graphF1Poly]; norm_num
  have hb : 0 < graphF1Poly.eval ((30862 : ℝ) / 10000) := by rw [eval_graphF1Poly]; norm_num
  refine ⟨gt_of_isGreatest_isRoot_of_eval_neg_of_eval_nonneg isGreatest_isRoot_graphF1Poly
    (by norm_num) ha hb.le,
    lt_of_isGreatest_isRoot_of_forall_ge_eval_pos isGreatest_isRoot_graphF1Poly fun x hx ↦ ?_⟩
  rw [eval_graphF1Poly]; have ht : 0 ≤ x - 30862 / 10000 := by linarith
  nlinarith [sq_nonneg (x - 30862 / 10000), mul_nonneg ht (sq_nonneg (x - 30862 / 10000))]
/-- **Errata witness (`n = 5`)**: `graphF1` is a 5-vertex connected `DCC₁`-free
graph with `(30861 : ℝ) / 10000 < graphF1.adjSpectralRadius`. -/
theorem exists_five_vertex_not_hasDCC1_gt_30861 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 5 ∧ G.Connected ∧ ¬ HasDCC1 G ∧
        (30861 : ℝ) / 10000 < G.adjSpectralRadius :=
  ⟨Fin 2 ⊕ {y : Fin 4 // y ≠ 0}, inferInstance, graphF1, inferInstance,
    by decide, connected_graphF1, not_hasDCC1_graphF1, graphF1_adjSpectralRadius_bounds.1⟩

end Papers.arxiv_2406_17820

end
