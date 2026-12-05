module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.ILP

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# LP Rounding Analysis (Lemmas 4.1 and 4.2), LP Optimality, and Lemma 5.1

This module formalizes the LP rounding algorithm and its analysis from Section 4 together with the
universal fractional upper bound from Section 5 of Dempsey, van Iersel, Jones, and Zeh
(`arXiv:2409.08440`):

* `BinaryPhyloTree.childEnd`, `BinaryPhyloTree.descendantEdges` (`D(e)`),
  `BinaryPhyloTree.descendantWeight` (`w(e)`), `RoundingRun`, and `IsRoundingOutput`.
* `exists_roundingOutput`: existence of a terminating rounding run for any nonnegative weight
  vector `x`.
* **Lemma 4.1** (`approximation_ratio`, `lem:approximation-ratio`, `main.tex:398-401`):
  `(E.card : ℝ) ≤ 4 * lpObj T₁ x`.
* **Lemma 4.2** (`feasible_solution`, `lem:feasible-solution`, `main.tex:433-436`):
  every rounding output `E` of a feasible fractional solution `x` satisfies `IsILPFeasible T i₀ E`.
* `four_approx_of_near_optimal_lp`: any feasible fractional solution with
  `lpObj (T i₀) x < (E_opt.card : ℝ) + 1 / 4` rounds to an agreement forest of size at most
  `4 * |F'|` for every agreement forest `F'`.
* `exists_lpOptimal`: existence of an exact optimal fractional solution of the LP relaxation of (1)
  via `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.
* **Lemma 5.1** (`exists_fractional_solution_div_four`, `lem:fractional-solution`,
  `main.tex:496-500`): there exists a feasible fractional solution `x` with
  `lpObj (T i₀) x = (Nat.card X : ℝ) / 4`.
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

section RootedEdges

variable {X : Type u}

/-- The unique vertex `v ≠ T.leaf r` whose parent edge in `T` rooted at `T.leaf r` equals `e`,
defaulting to `T.leaf r` when `e ∉ T.edges`. -/
noncomputable def BinaryPhyloTree.childEnd (T : BinaryPhyloTree X) (r : X)
    (e : Sym2 T.V) : T.V := by
  classical
  exact if h : ∃ v : T.V, v ≠ T.leaf r ∧ s(T.isTree.treeParent (T.leaf r) v, v) = e
    then Classical.choose h else T.leaf r

/-- Every edge `e ∈ T.edges` has a unique child endpoint `v ≠ T.leaf r` with
`s(treeParent (T.leaf r) v, v) = e`. -/
private theorem exists_childEnd_of_mem_edges (T : BinaryPhyloTree X) (r : X)
    {e : Sym2 T.V} (he : e ∈ T.edges) :
    ∃ v : T.V, v ≠ T.leaf r ∧ s(T.isTree.treeParent (T.leaf r) v, v) = e := by
  obtain ⟨u, v⟩ := e
  have huv : T.graph.Adj u v := (T.mem_edges_iff).mp he
  rcases (T.isTree.adj_iff_isChild_or_isChild (o := T.leaf r)).mp huv with h | h
  · refine ⟨v, h.ne_root, ?_⟩
    rw [T.isTree.isAncestor_treeParent_of_isChild h]
  · refine ⟨u, h.ne_root, ?_⟩
    rw [T.isTree.isAncestor_treeParent_of_isChild h, Sym2.eq_swap]

/-- For `e ∈ T.edges`, `T.childEnd r e ≠ T.leaf r` and
`s(treeParent (T.leaf r) (T.childEnd r e), T.childEnd r e) = e`. -/
theorem BinaryPhyloTree.childEnd_spec (T : BinaryPhyloTree X) (r : X)
    {e : Sym2 T.V} (he : e ∈ T.edges) :
    T.childEnd r e ≠ T.leaf r ∧
      s(T.isTree.treeParent (T.leaf r) (T.childEnd r e), T.childEnd r e) = e := by
  have hex := exists_childEnd_of_mem_edges T r he
  have hval : T.childEnd r e = Classical.choose hex := by
    unfold BinaryPhyloTree.childEnd
    simp only [hex, ↓reduceDIte]
  rw [hval]
  exact Classical.choose_spec hex

/-- `T.childEnd r` is injective on `T.edges`. -/
theorem BinaryPhyloTree.childEnd_injOn (T : BinaryPhyloTree X) (r : X) :
    Set.InjOn (T.childEnd r) (T.edges : Set (Sym2 T.V)) := by
  intro e₁ he₁ e₂ he₂ heq
  have h1 := (T.childEnd_spec r he₁).2
  have h2 := (T.childEnd_spec r he₂).2
  rw [← h1, ← h2, heq]

/-- For any non-root vertex `v ≠ T.leaf r`, the child endpoint of its parent edge is `v`. -/
theorem BinaryPhyloTree.childEnd_parentEdge (T : BinaryPhyloTree X) (r : X)
    {v : T.V} (hv : v ≠ T.leaf r) :
    T.childEnd r s(T.isTree.treeParent (T.leaf r) v, v) = v := by
  have he : s(T.isTree.treeParent (T.leaf r) v, v) ∈ T.edges :=
    (T.mem_edges_iff).mpr (T.isTree.adj_treeParent hv)
  have hspec := T.childEnd_spec r he
  have hch1 : T.isTree.IsChild (T.leaf r)
      (T.isTree.treeParent (T.leaf r) (T.childEnd r s(T.isTree.treeParent (T.leaf r) v, v)))
      (T.childEnd r s(T.isTree.treeParent (T.leaf r) v, v)) :=
    T.isTree.isChild_treeParent hspec.1
  have hch2 : T.isTree.IsChild (T.leaf r) (T.isTree.treeParent (T.leaf r) v) v :=
    T.isTree.isChild_treeParent hv
  rcases Sym2.eq_iff.mp hspec.2 with ⟨-, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exfalso
    have hd1 := (T.isTree.isChild_iff_adj_and_dist_eq.mp hch1).2
    have hd2 := (T.isTree.isChild_iff_adj_and_dist_eq.mp hch2).2
    rw [h1, h2] at hd1
    omega

/-- The set `D(e)` of descendant edges of `e` in the same connected component of `T - E` as
`v_e = T.childEnd r e` (`main.tex:375-378`). -/
noncomputable def BinaryPhyloTree.descendantEdges (T : BinaryPhyloTree X) (r : X)
    (E : Finset (Sym2 T.V)) (e : Sym2 T.V) : Finset (Sym2 T.V) := by
  classical
  exact T.edges.filter fun f ↦
    T.isTree.IsAncestor (T.leaf r) (T.childEnd r e) (T.childEnd r f) ∧
    ∀ g ∈ (T.isTree.uniquePath (T.childEnd r e) (T.childEnd r f)).edges, g ∉ E

/-- Membership characterization for `T.descendantEdges r E e`. -/
theorem BinaryPhyloTree.mem_descendantEdges_iff (T : BinaryPhyloTree X) (r : X)
    (E : Finset (Sym2 T.V)) {e f : Sym2 T.V} :
    f ∈ T.descendantEdges r E e ↔
      f ∈ T.edges ∧
      T.isTree.IsAncestor (T.leaf r) (T.childEnd r e) (T.childEnd r f) ∧
      ∀ g ∈ (T.isTree.uniquePath (T.childEnd r e) (T.childEnd r f)).edges, g ∉ E := by
  classical
  simp only [descendantEdges, Finset.mem_filter]

/-- `T.descendantEdges r E e ⊆ T.edges`. -/
theorem BinaryPhyloTree.descendantEdges_subset_edges (T : BinaryPhyloTree X) (r : X)
    (E : Finset (Sym2 T.V)) (e : Sym2 T.V) :
    T.descendantEdges r E e ⊆ T.edges := by
  intro f hf
  exact ((T.mem_descendantEdges_iff r E).mp hf).1

/-- Every edge `e ∈ T.edges` belongs to its own descendant set `T.descendantEdges r E e`. -/
theorem BinaryPhyloTree.self_mem_descendantEdges (T : BinaryPhyloTree X) (r : X)
    (E : Finset (Sym2 T.V)) {e : Sym2 T.V} (he : e ∈ T.edges) :
    e ∈ T.descendantEdges r E e := by
  rw [T.mem_descendantEdges_iff]
  refine ⟨he, T.isTree.isAncestor_refl _ _, ?_⟩
  rw [T.isTree.uniquePath_self]
  simp

/-- Adding edges to `E` shrinks `T.descendantEdges r E e`. -/
theorem BinaryPhyloTree.descendantEdges_anti (T : BinaryPhyloTree X) (r : X)
    {E₁ E₂ : Finset (Sym2 T.V)} (hsub : E₁ ⊆ E₂) (e : Sym2 T.V) :
    T.descendantEdges r E₂ e ⊆ T.descendantEdges r E₁ e := by
  intro f hf
  rw [T.mem_descendantEdges_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, fun g hg h1 ↦ hf.2.2 g hg (hsub h1)⟩

/-- The descendant weight `w(e) = ∑ f ∈ D(e), x f` (`main.tex:379`). -/
noncomputable def BinaryPhyloTree.descendantWeight (T : BinaryPhyloTree X) (r : X)
    (x : Sym2 T.V → ℝ) (E : Finset (Sym2 T.V)) (e : Sym2 T.V) : ℝ :=
  ∑ f ∈ T.descendantEdges r E e, x f

/-- Formula for `T.descendantWeight r x E e`. -/
theorem BinaryPhyloTree.descendantWeight_eq (T : BinaryPhyloTree X) (r : X)
    (x : Sym2 T.V → ℝ) (E : Finset (Sym2 T.V)) (e : Sym2 T.V) :
    T.descendantWeight r x E e = ∑ f ∈ T.descendantEdges r E e, x f := by
  rfl

/-- Adding edges to `E` cannot increase `T.descendantWeight r x E e` for nonnegative `x`. -/
theorem BinaryPhyloTree.descendantWeight_anti (T : BinaryPhyloTree X) (r : X)
    {x : Sym2 T.V → ℝ} (hx : ∀ f ∈ T.edges, 0 ≤ x f)
    {E₁ E₂ : Finset (Sym2 T.V)} (hsub : E₁ ⊆ E₂) (e : Sym2 T.V) :
    T.descendantWeight r x E₂ e ≤ T.descendantWeight r x E₁ e := by
  rw [T.descendantWeight_eq, T.descendantWeight_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (T.descendantEdges_anti r hsub e)
    fun f hf _ ↦ hx f (T.descendantEdges_subset_edges r E₁ e hf)

/-- If `IsAncestor o u v`, then every vertex on `uniquePath u v` lies in `sector o u`. -/
private theorem mem_sector_of_mem_uniquePath_desc (T : BinaryPhyloTree X) (r : X) {u v z : T.V}
    (huv : T.isTree.IsAncestor (T.leaf r) u v) (hz : z ∈ (T.isTree.uniquePath u v).support) :
    T.isTree.IsAncestor (T.leaf r) u z := by
  have happ := T.isTree.uniquePath_append_of_mem_support huv
  have hz_all : z ∈ (T.isTree.uniquePath (T.leaf r) v).support := by
    rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hz
  have hd1 := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hz
  have hd2 := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hz_all
  have hd3 := T.isTree.isAncestor_iff_dist_add_dist_eq.mp huv
  exact T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- For any edge `e ∈ T.edges` and descendant `v` of `v_e = T.childEnd r e`, `e` itself does not
appear on `uniquePath v_e v`. -/
private theorem edge_notMem_uniquePath_of_isAncestor (T : BinaryPhyloTree X) (r : X)
    {e : Sym2 T.V} (he : e ∈ T.edges) {v : T.V}
    (hanc : T.isTree.IsAncestor (T.leaf r) (T.childEnd r e) v) :
    e ∉ (T.isTree.uniquePath (T.childEnd r e) v).edges := by
  intro hmem
  obtain ⟨hne, hpar⟩ := T.childEnd_spec r he
  have hmem' : s(T.isTree.treeParent (T.leaf r) (T.childEnd r e), T.childEnd r e) ∈
      (T.isTree.uniquePath (T.childEnd r e) v).edges := hpar.symm ▸ hmem
  have hpar_supp : T.isTree.treeParent (T.leaf r) (T.childEnd r e) ∈
      (T.isTree.uniquePath (T.childEnd r e) v).support :=
    Walk.fst_mem_support_of_mem_edges _ hmem'
  have hpar_anc := mem_sector_of_mem_uniquePath_desc T r hanc hpar_supp
  exact T.isTree.notMem_sector_of_isChild (T.isTree.isChild_treeParent hne) hpar_anc

/-- If `IsAncestor o u v` and `u ≠ v`, then `v`'s parent edge `s(treeParent o v, v)` belongs to
`(uniquePath u v).edges`. -/
private theorem parentEdge_mem_uniquePath_of_isAncestor_ne (T : BinaryPhyloTree X) (r : X)
    {u v : T.V} (huv : T.isTree.IsAncestor (T.leaf r) u v) (hne : u ≠ v) :
    s(T.isTree.treeParent (T.leaf r) v, v) ∈ (T.isTree.uniquePath u v).edges := by
  have hv_ne : v ≠ T.leaf r := fun h ↦ hne (T.isTree.isAncestor_root_iff.mp (h ▸ huv))
  have hup : T.isTree.IsAncestor (T.leaf r) u (T.isTree.treeParent (T.leaf r) v) := by
    rcases (T.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp huv with rfl | h
    · exact (hne rfl).elim
    · exact h
  have hpar_mem : T.isTree.treeParent (T.leaf r) v ∈ (T.isTree.uniquePath u v).support := by
    have hd1 := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hup
    have hd2 := T.isTree.isAncestor_iff_dist_add_dist_eq.mp huv
    have hd3 := (T.isTree.isChild_iff_adj_and_dist_eq.mp (T.isTree.isChild_treeParent hv_ne)).2
    have hp : ((T.isTree.uniquePath u (T.isTree.treeParent (T.leaf r) v)).append
        (Walk.cons (T.isTree.adj_treeParent hv_ne) Walk.nil)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      have hp1 := (T.isTree.uniquePath_isPath u (T.isTree.treeParent (T.leaf r) v)).support_nodup
      refine List.nodup_append.mpr ⟨hp1, by simp, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hy
      subst hy
      have hx_anc := mem_sector_of_mem_uniquePath_desc T r hup hx
      have hlen1 := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
      have hlen2 := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hx_anc
      omega
    have heq := T.isTree.uniquePath_eq_of_isPath hp
    rw [← heq, Walk.mem_support_append_iff]
    exact Or.inr (by simp)
  have happ := T.isTree.uniquePath_append_of_mem_support hpar_mem
  have hstep : T.isTree.uniquePath (T.isTree.treeParent (T.leaf r) v) v =
      Walk.cons (T.isTree.adj_treeParent hv_ne) Walk.nil :=
    (T.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
      (by simp [(T.isTree.adj_treeParent hv_ne).ne]))).symm
  rw [← happ, hstep, Walk.edges_append, List.mem_append]
  exact Or.inr (by simp)

/-- If `e` appears on `uniquePath u v` with `IsAncestor o u v`, then `e ∈ T.edges`,
`IsAncestor o u (childEnd e)`, `IsAncestor o (childEnd e) v`, and `u ≠ childEnd e`. -/
private theorem isAncestor_between_of_mem_uniquePath_edges (T : BinaryPhyloTree X) (r : X)
    {u v : T.V} (huv : T.isTree.IsAncestor (T.leaf r) u v)
    {e : Sym2 T.V} (he_mem : e ∈ (T.isTree.uniquePath u v).edges) :
    e ∈ T.edges ∧
    T.isTree.IsAncestor (T.leaf r) u (T.childEnd r e) ∧
    T.isTree.IsAncestor (T.leaf r) (T.childEnd r e) v ∧
    u ≠ T.childEnd r e := by
  have he_E : e ∈ T.edges := (T.mem_edges_iff).mpr (Walk.edges_subset_edgeSet _ he_mem)
  obtain ⟨hne, hpar⟩ := T.childEnd_spec r he_E
  set w := T.childEnd r e
  set p := T.isTree.treeParent (T.leaf r) w
  have he_pw : s(p, w) ∈ (T.isTree.uniquePath u v).edges := hpar.symm ▸ he_mem
  have hp_supp : p ∈ (T.isTree.uniquePath u v).support := Walk.fst_mem_support_of_mem_edges _ he_pw
  have hw_supp : w ∈ (T.isTree.uniquePath u v).support := Walk.snd_mem_support_of_mem_edges _ he_pw
  have huw : T.isTree.IsAncestor (T.leaf r) u w := mem_sector_of_mem_uniquePath_desc T r huv hw_supp
  have hup : T.isTree.IsAncestor (T.leaf r) u p := mem_sector_of_mem_uniquePath_desc T r huv hp_supp
  have hwv : T.isTree.IsAncestor (T.leaf r) w v := by
    have happ := T.isTree.uniquePath_append_of_mem_support huv
    have hw_all : w ∈ (T.isTree.uniquePath (T.leaf r) v).support := by
      rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hw_supp
    exact hw_all
  have hne_uw : u ≠ w := by
    intro h; subst h
    exact T.isTree.notMem_sector_of_isChild (T.isTree.isChild_treeParent hne) hup
  exact ⟨he_E, huw, hwv, hne_uw⟩

/-- If `IsAncestor o u w` and `IsAncestor o w v`, then `w ∈ (uniquePath u v).support`. -/
private theorem mem_uniquePath_of_isAncestor_between (T : BinaryPhyloTree X) (r : X)
    {u w v : T.V} (huw : T.isTree.IsAncestor (T.leaf r) u w)
    (hwv : T.isTree.IsAncestor (T.leaf r) w v) :
    w ∈ (T.isTree.uniquePath u v).support := by
  have huv := T.isTree.isAncestor_trans huw hwv
  have hsub := T.isTree.uniquePath_append_of_mem_support huv
  have hw_in : w ∈ (T.isTree.uniquePath (T.leaf r) v).support := hwv
  rw [← hsub, Walk.mem_support_append_iff] at hw_in
  rcases hw_in with hw1 | hw2
  · have heq : u = w := T.isTree.isAncestor_antisymm huw hw1
    rw [heq]; exact Walk.start_mem_support _
  · exact hw2

/-- Any two distinct edges `e₁, e₂ ∈ E ∩ T.edges` have disjoint descendant edge sets
`D_E(e₁)` and `D_E(e₂)` (`main.tex:407-408`). -/
theorem BinaryPhyloTree.disjoint_descendantEdges_of_mem (T : BinaryPhyloTree X) (r : X)
    {E : Finset (Sym2 T.V)} {e₁ e₂ : Sym2 T.V}
    (he₁T : e₁ ∈ T.edges) (he₂T : e₂ ∈ T.edges)
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (hne : e₁ ≠ e₂) :
    Disjoint (T.descendantEdges r E e₁) (T.descendantEdges r E e₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  obtain ⟨-, h1f, hav1⟩ := (T.mem_descendantEdges_iff r E).mp hf₁
  obtain ⟨-, h2f, hav2⟩ := (T.mem_descendantEdges_iff r E).mp hf₂
  have h_order : T.isTree.IsAncestor (T.leaf r) (T.childEnd r e₁) (T.childEnd r e₂) ∨
      T.isTree.IsAncestor (T.leaf r) (T.childEnd r e₂) (T.childEnd r e₁) := by
    by_cases hle : T.graph.dist (T.leaf r) (T.childEnd r e₁) ≤
        T.graph.dist (T.leaf r) (T.childEnd r e₂)
    · left
      have happ := T.isTree.uniquePath_append_of_mem_support h2f
      have h1_supp : T.childEnd r e₁ ∈ (T.isTree.uniquePath (T.leaf r) (T.childEnd r e₂)).support ∨
          T.childEnd r e₁ ∈ (T.isTree.uniquePath (T.childEnd r e₂) (T.childEnd r f)).support := by
        rw [← Walk.mem_support_append_iff, happ]; exact h1f
      rcases h1_supp with h | h
      · exact h
      · have h21 := mem_sector_of_mem_uniquePath_desc T r h2f h
        have heq_v : T.childEnd r e₁ = T.childEnd r e₂ := by
          by_contra hne'
          have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne h21 (Ne.symm hne')
          rw [vertexLength_def, vertexLength_def] at hlt; omega
        rw [heq_v]; exact T.isTree.isAncestor_refl _ _
    · right
      have happ := T.isTree.uniquePath_append_of_mem_support h1f
      have h2_supp : T.childEnd r e₂ ∈ (T.isTree.uniquePath (T.leaf r) (T.childEnd r e₁)).support ∨
          T.childEnd r e₂ ∈ (T.isTree.uniquePath (T.childEnd r e₁) (T.childEnd r f)).support := by
        rw [← Walk.mem_support_append_iff, happ]; exact h2f
      rcases h2_supp with h | h
      · exact h
      · have h12 := mem_sector_of_mem_uniquePath_desc T r h1f h
        have hlen := T.isTree.vertexLength_le_of_isAncestor h12
        rw [vertexLength_def, vertexLength_def] at hlen; omega
  have hmem_path : ∀ {a b : Sym2 T.V}, a ≠ b → a ∈ T.edges → b ∈ T.edges →
      T.isTree.IsAncestor (T.leaf r) (T.childEnd r a) (T.childEnd r b) →
      T.isTree.IsAncestor (T.leaf r) (T.childEnd r b) (T.childEnd r f) →
      b ∈ (T.isTree.uniquePath (T.childEnd r a) (T.childEnd r f)).edges := by
    intro a b hab haE hbE hab_anc hbf_anc
    have hne_v : T.childEnd r a ≠ T.childEnd r b := fun h ↦ hab (T.childEnd_injOn r haE hbE h)
    have h_ab : b ∈ (T.isTree.uniquePath (T.childEnd r a) (T.childEnd r b)).edges := by
      have h := parentEdge_mem_uniquePath_of_isAncestor_ne T r hab_anc hne_v
      rwa [(T.childEnd_spec r hbE).2] at h
    have hb_on := mem_uniquePath_of_isAncestor_between T r hab_anc hbf_anc
    have happ' := T.isTree.uniquePath_append_of_mem_support hb_on
    rw [← happ', Walk.edges_append, List.mem_append]
    exact Or.inl h_ab
  rcases h_order with h12 | h21
  · exact hav1 e₂ (hmem_path hne he₁T he₂T h12 h2f) he₂
  · exact hav2 e₁ (hmem_path hne.symm he₂T he₁T h21 h1f) he₁

/-- Inserting `e ∈ T.edges` into `E` leaves `D(e)` unchanged. -/
private theorem descendantEdges_add_self (T : BinaryPhyloTree X) (r : X)
    {E E' : Finset (Sym2 T.V)} {e : Sym2 T.V} (he : e ∈ T.edges)
    (hE' : ∀ g, g ∈ E' ↔ g = e ∨ g ∈ E) :
    T.descendantEdges r E' e = T.descendantEdges r E e := by
  ext f
  simp only [T.mem_descendantEdges_iff, hE', not_or]
  constructor
  · rintro ⟨hf, hanc, hav⟩
    exact ⟨hf, hanc, fun g hg ↦ (hav g hg).2⟩
  · rintro ⟨hf, hanc, hav⟩
    refine ⟨hf, hanc, fun g hg ↦ ⟨fun hge ↦ ?_, hav g hg⟩⟩
    exact edge_notMem_uniquePath_of_isAncestor T r he hanc (hge ▸ hg)

/-- Inserting `e` into `E` leaves `D(e')` unchanged whenever `e ∉ D_E(e')`. -/
private theorem descendantEdges_add_of_notMem (T : BinaryPhyloTree X) (r : X)
    {E E' : Finset (Sym2 T.V)} {e e' : Sym2 T.V} (hnot : e ∉ T.descendantEdges r E e')
    (hE' : ∀ g, g ∈ E' ↔ g = e ∨ g ∈ E) :
    T.descendantEdges r E' e' = T.descendantEdges r E e' := by
  ext f
  simp only [T.mem_descendantEdges_iff, hE', not_or]
  constructor
  · rintro ⟨hf, hanc, hav⟩
    exact ⟨hf, hanc, fun g hg ↦ (hav g hg).2⟩
  · rintro ⟨hf, hanc, hav⟩
    refine ⟨hf, hanc, fun g hg ↦ ⟨fun hge ↦ ?_, hav g hg⟩⟩
    subst hge
    apply hnot
    obtain ⟨heT, h1, h2, -⟩ := isAncestor_between_of_mem_uniquePath_edges T r hanc hg
    rw [T.mem_descendantEdges_iff]
    refine ⟨heT, h1, fun g' hg' ↦ ?_⟩
    have hm := mem_uniquePath_of_isAncestor_between T r h1 h2
    have happ := T.isTree.uniquePath_append_of_mem_support hm
    apply hav g'
    rw [← happ, Walk.edges_append, List.mem_append]
    exact Or.inl hg'

end RootedEdges

/-! ### Section 4: Rounding Algorithm, Lemma 4.1, and Lemma 4.2 -/

section RoundingAnalysis

variable {X : Type u} {ι : Type*}

/-- A valid execution trace of the bottom-up LP rounding procedure (`main.tex:372-388`): starting
from `∅`, repeatedly add an edge `e ∈ T.edges \ E` satisfying `(*)` (`w(e) ≥ 1/4` and
`w(f) < 1/4` for all `f ∈ D(e) \ {e}`). -/
inductive RoundingRun (T : BinaryPhyloTree X) (r : X) (x : Sym2 T.V → ℝ) :
    Finset (Sym2 T.V) → Prop
  | empty : RoundingRun T r x ∅
  | step {E E' : Finset (Sym2 T.V)} {e : Sym2 T.V} :
      RoundingRun T r x E →
      e ∈ T.edges → e ∉ E →
      (∀ g, g ∈ E' ↔ g = e ∨ g ∈ E) →
      (1 / 4 : ℝ) ≤ T.descendantWeight r x E e →
      (∀ f ∈ T.descendantEdges r E e, f ≠ e → T.descendantWeight r x E f < 1 / 4) →
      RoundingRun T r x E'

/-- An edge set `E` is a *rounding output* of the LP rounding algorithm (`main.tex:372-388`) on
`(T, r, x)` if it is produced by a valid `RoundingRun` and terminates with `w(e) < 1/4` for every
remaining edge `e ∈ T.edges \ E`. -/
def IsRoundingOutput (T : BinaryPhyloTree X) (r : X) (x : Sym2 T.V → ℝ)
    (E : Finset (Sym2 T.V)) : Prop :=
  RoundingRun T r x E ∧ ∀ e ∈ T.edges, e ∉ E → T.descendantWeight r x E e < 1 / 4

/-- Characterization of `IsRoundingOutput T r x E`. -/
theorem isRoundingOutput_iff {T : BinaryPhyloTree X} {r : X} {x : Sym2 T.V → ℝ}
    {E : Finset (Sym2 T.V)} :
    IsRoundingOutput T r x E ↔
      RoundingRun T r x E ∧ ∀ e ∈ T.edges, e ∉ E → T.descendantWeight r x E e < 1 / 4 :=
  Iff.rfl

/-- Every valid `RoundingRun` preserves `E ⊆ T.edges` and that every chosen edge `e ∈ E`
still has `w_E(e) ≥ 1/4` and `w_E(f) < 1/4` for all strict descendants `f ∈ D_E(e) \ {e}`. -/
private theorem roundingRun_invariant {T : BinaryPhyloTree X} {r : X} {x : Sym2 T.V → ℝ}
    (hx : ∀ f ∈ T.edges, 0 ≤ x f) {E : Finset (Sym2 T.V)} (hrun : RoundingRun T r x E) :
    E ⊆ T.edges ∧
      ∀ e ∈ E, (1 / 4 : ℝ) ≤ T.descendantWeight r x E e ∧
        ∀ f ∈ T.descendantEdges r E e, f ≠ e → T.descendantWeight r x E f < 1 / 4 := by
  induction hrun with
  | empty => exact ⟨Finset.empty_subset _, by simp⟩
  | @step E E' e _ heT henot hE' hwe hstrict ih =>
    obtain ⟨hEsub, hinv⟩ := ih
    have hsub_ins : E ⊆ E' := fun g hg ↦ (hE' g).mpr (Or.inr hg)
    have hE'sub : E' ⊆ T.edges := fun g hg ↦ by
      rcases (hE' g).mp hg with rfl | hgE
      · exact heT
      · exact hEsub hgE
    refine ⟨hE'sub, fun e' he' ↦ ?_⟩
    rcases (hE' e').mp he' with he'eq | he'E
    · subst he'eq
      have hDeq : T.descendantEdges r E' e' = T.descendantEdges r E e' :=
        descendantEdges_add_self T r heT hE'
      have hweq : T.descendantWeight r x E' e' = T.descendantWeight r x E e' := by
        simp only [BinaryPhyloTree.descendantWeight_eq, hDeq]
      refine ⟨hweq ▸ hwe, fun f hf hfe ↦ ?_⟩
      rw [hDeq] at hf
      exact (T.descendantWeight_anti r hx hsub_ins f).trans_lt (hstrict f hf hfe)
    · have he_not_D : e ∉ T.descendantEdges r E e' := by
        intro hmem
        have hne : e ≠ e' := fun h ↦ henot (h ▸ he'E)
        have hlt := (hinv e' he'E).2 e hmem hne
        linarith
      have hDeq : T.descendantEdges r E' e' = T.descendantEdges r E e' :=
        descendantEdges_add_of_notMem T r he_not_D hE'
      have hweq : T.descendantWeight r x E' e' = T.descendantWeight r x E e' := by
        simp only [BinaryPhyloTree.descendantWeight_eq, hDeq]
      refine ⟨hweq ▸ (hinv e' he'E).1, fun f hf hfe' ↦ ?_⟩
      rw [hDeq] at hf
      exact (T.descendantWeight_anti r hx hsub_ins f).trans_lt ((hinv e' he'E).2 f hf hfe')

/-- Existence of a terminating rounding output for every nonnegative edge weighting `x`. -/
theorem exists_roundingOutput (T : BinaryPhyloTree X) (r : X) {x : Sym2 T.V → ℝ}
    (hx : ∀ f ∈ T.edges, 0 ≤ x f) :
    ∃ E : Finset (Sym2 T.V), IsRoundingOutput T r x E := by
  classical
  let Runs : Finset (Finset (Sym2 T.V)) := T.edges.powerset.filter fun E ↦ RoundingRun T r x E
  have hne : Runs.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), RoundingRun.empty⟩⟩
  obtain ⟨E, hER, hEmax⟩ := Runs.exists_max_image Finset.card hne
  have hrun : RoundingRun T r x E := (Finset.mem_filter.mp hER).2
  have hEsub : E ⊆ T.edges := (roundingRun_invariant hx hrun).1
  refine ⟨E, hrun, fun e heT henot ↦ ?_⟩
  by_contra hge
  push Not at hge
  let Elig : Finset (Sym2 T.V) :=
    T.edges.filter fun e' ↦ e' ∉ E ∧ (1 / 4 : ℝ) ≤ T.descendantWeight r x E e'
  have hElig_ne : Elig.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heT, henot, hge⟩⟩
  obtain ⟨eOpt, heOptM, heOptMax⟩ :=
    Elig.exists_max_image (fun f ↦ T.graph.dist (T.leaf r) (T.childEnd r f)) hElig_ne
  obtain ⟨heOptT, heOptNot, hweOpt⟩ := Finset.mem_filter.mp heOptM
  have hstrict : ∀ f ∈ T.descendantEdges r E eOpt, f ≠ eOpt →
      T.descendantWeight r x E f < 1 / 4 := by
    intro f hf hfe
    obtain ⟨hfT, hanc, hav⟩ := (T.mem_descendantEdges_iff r E).mp hf
    have hne_v : T.childEnd r eOpt ≠ T.childEnd r f :=
      fun h ↦ hfe (T.childEnd_injOn r hfT heOptT h.symm)
    have hlt_d : T.graph.dist (T.leaf r) (T.childEnd r eOpt) <
        T.graph.dist (T.leaf r) (T.childEnd r f) := by
      have h := T.isTree.vertexLength_lt_of_isAncestor_ne hanc hne_v
      rwa [vertexLength_def, vertexLength_def] at h
    have hfnotE : f ∉ E := by
      have hf_on : f ∈ (T.isTree.uniquePath (T.childEnd r eOpt) (T.childEnd r f)).edges := by
        have h := parentEdge_mem_uniquePath_of_isAncestor_ne T r hanc hne_v
        rwa [(T.childEnd_spec r hfT).2] at h
      exact hav f hf_on
    by_contra hwf
    push Not at hwf
    have hf_elig : f ∈ Elig := Finset.mem_filter.mpr ⟨hfT, hfnotE, hwf⟩
    have hle_d := heOptMax f hf_elig
    omega
  have hrun' : RoundingRun T r x (insert eOpt E) :=
    RoundingRun.step hrun heOptT heOptNot (fun g ↦ Finset.mem_insert) hweOpt hstrict
  have hmem' : insert eOpt E ∈ Runs := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨heOptT, hEsub⟩), hrun'⟩
  have hcard_le := hEmax (insert eOpt E) hmem'
  rw [Finset.card_insert_of_notMem heOptNot] at hcard_le
  omega

/-- **Lemma 4.1** (`lem:approximation-ratio`, `main.tex:398-401`): Any edge set `E` produced by
the rounding algorithm on a nonnegative fractional assignment `x` satisfies
`|E| ≤ 4 ∑_{e ∈ E(T₁)} x_e`. -/
theorem approximation_ratio (T₁ : BinaryPhyloTree X) (r : X) {x : Sym2 T₁.V → ℝ}
    (hx : ∀ e ∈ T₁.edges, 0 ≤ x e) {E : Finset (Sym2 T₁.V)} (hrun : RoundingRun T₁ r x E) :
    (E.card : ℝ) ≤ 4 * lpObj T₁ x := by
  classical
  obtain ⟨hEsub, hinv⟩ := roundingRun_invariant hx hrun
  have hdisj : Set.PairwiseDisjoint (E : Set (Sym2 T₁.V)) (T₁.descendantEdges r E) := by
    intro e₁ he₁ e₂ he₂ hne
    exact T₁.disjoint_descendantEdges_of_mem r (hEsub he₁) (hEsub he₂) he₁ he₂ hne
  have hbi_sub : E.biUnion (T₁.descendantEdges r E) ⊆ T₁.edges := by
    intro f hf
    obtain ⟨e, -, hfe⟩ := Finset.mem_biUnion.mp hf
    exact T₁.descendantEdges_subset_edges r E e hfe
  have h1 : (E.card : ℝ) * (1 / 4 : ℝ) ≤ ∑ e ∈ E, T₁.descendantWeight r x E e := by
    calc (E.card : ℝ) * (1 / 4 : ℝ)
        = ∑ _e ∈ E, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ e ∈ E, T₁.descendantWeight r x E e :=
          Finset.sum_le_sum fun e he ↦ (hinv e he).1
  have h2 : ∑ e ∈ E, T₁.descendantWeight r x E e =
      ∑ f ∈ E.biUnion (T₁.descendantEdges r E), x f := by
    rw [Finset.sum_biUnion hdisj]
    rfl
  have h3 : ∑ f ∈ E.biUnion (T₁.descendantEdges r E), x f ≤ lpObj T₁ x := by
    rw [lpObj_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun f hf _ ↦ hx f hf
  linarith

/-- Helper: `∑ e ∈ s ∪ t, f e ≤ ∑ e ∈ s, f e + ∑ e ∈ t, f e` for nonnegative `f` on `s ∩ t`. -/
private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s ∩ t, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg hf
  linarith

/-- For any vertex `u` that is an ancestor of `v` in `T` rooted at `T.leaf r`, if `uniquePath u v`
contains no edge of `E` and every edge `e ∈ T.edges \ E` has `w_E(e) < 1/4`, then the sum of `x`
along `(uniquePath u v).edges` is strictly less than `1 / 4`. -/
private theorem sum_uniquePath_lt_quarter (T : BinaryPhyloTree X) (r : X) {x : Sym2 T.V → ℝ}
    (hx : ∀ e ∈ T.edges, 0 ≤ x e) {E : Finset (Sym2 T.V)} [DecidableEq (Sym2 T.V)]
    (hterm : ∀ e ∈ T.edges, e ∉ E → T.descendantWeight r x E e < 1 / 4)
    {u v : T.V} (huv : T.isTree.IsAncestor (T.leaf r) u v)
    (havoid : ∀ e ∈ (T.isTree.uniquePath u v).edges, e ∉ E) :
    ∑ e ∈ (T.isTree.uniquePath u v).edges.toFinset, x e < 1 / 4 := by
  by_cases heq : u = v
  · subst heq
    rw [T.isTree.uniquePath_self]
    norm_num
  · let c := (T.isTree.uniquePath u v).snd
    have hc_adj : T.graph.Adj u c := (isTree_mem_sector_snd_uniquePath T.isTree heq).1
    have hc_on : c ∈ (T.isTree.uniquePath u v).support :=
      Walk.getVert_mem_support _ 1
    have huc : T.isTree.IsChild (T.leaf r) u c := by
      refine ⟨hc_adj, mem_sector_of_mem_uniquePath_desc T r huv hc_on⟩
    have hcv : T.isTree.IsAncestor (T.leaf r) c v := by
      have happ := T.isTree.uniquePath_append_of_mem_support huv
      have hc_all : c ∈ (T.isTree.uniquePath (T.leaf r) v).support := by
        rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hc_on
      exact hc_all
    let e₀ : Sym2 T.V := s(u, c)
    have he₀T : e₀ ∈ T.edges := (T.mem_edges_iff).mpr hc_adj
    have he₀_on : e₀ ∈ (T.isTree.uniquePath u v).edges := by
      have h0 : T.isTree.uniquePath u v =
          Walk.cons hc_adj (T.isTree.uniquePath c v) := by
        have happ := T.isTree.uniquePath_append_of_mem_support hc_on
        have h1 : T.isTree.uniquePath u c = Walk.cons hc_adj Walk.nil :=
          (T.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [hc_adj.ne]))).symm
        rw [← happ, h1]; rfl
      rw [h0]; simp [e₀]
    have he₀_notE : e₀ ∉ E := havoid e₀ he₀_on
    have he₀_child : T.childEnd r e₀ = c := by
      have hp : T.isTree.treeParent (T.leaf r) c = u :=
        T.isTree.isAncestor_treeParent_of_isChild huc
      simpa [e₀, hp] using T.childEnd_parentEdge r huc.ne_root
    have hsub : (T.isTree.uniquePath u v).edges.toFinset ⊆ T.descendantEdges r E e₀ := by
      intro f hf
      rw [List.mem_toFinset] at hf
      obtain ⟨hfT, huf, hfv, hne_uf⟩ := isAncestor_between_of_mem_uniquePath_edges T r huv hf
      rw [T.mem_descendantEdges_iff, he₀_child]
      have hcf : T.isTree.IsAncestor (T.leaf r) c (T.childEnd r f) := by
        have hf_supp : T.childEnd r f ∈ (T.isTree.uniquePath u v).support := by
          obtain ⟨-, hpar⟩ := T.childEnd_spec r hfT
          exact Walk.snd_mem_support_of_mem_edges _ (hpar.symm ▸ hf)
        have h0 : T.isTree.uniquePath u v = Walk.cons hc_adj (T.isTree.uniquePath c v) := by
          have happ := T.isTree.uniquePath_append_of_mem_support hc_on
          have h1 : T.isTree.uniquePath u c = Walk.cons hc_adj Walk.nil :=
            (T.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
              (by simp [hc_adj.ne]))).symm
          rw [← happ, h1]; rfl
        rw [h0, Walk.support_cons, List.mem_cons] at hf_supp
        rcases hf_supp with hcontra | hmem
        · exact (hne_uf hcontra.symm).elim
        · exact mem_sector_of_mem_uniquePath_desc T r hcv hmem
      refine ⟨hfT, hcf, fun g hg ↦ ?_⟩
      apply havoid g
      have hc_mem := mem_uniquePath_of_isAncestor_between T r huc.isAncestor hcv
      have happ1 := T.isTree.uniquePath_append_of_mem_support hc_mem
      have hf_mem := mem_uniquePath_of_isAncestor_between T r hcf hfv
      have happ2 := T.isTree.uniquePath_append_of_mem_support hf_mem
      rw [← happ1, ← happ2, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
      exact Or.inr (Or.inl hg)
    calc ∑ f ∈ (T.isTree.uniquePath u v).edges.toFinset, x f
        ≤ ∑ f ∈ T.descendantEdges r E e₀, x f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ ↦
            hx f (T.descendantEdges_subset_edges r E e₀ hf)
      _ = T.descendantWeight r x E e₀ := rfl
      _ < 1 / 4 := hterm e₀ he₀T he₀_notE

/-- Any two leaves `a, b` with `E(T[{a, b}]) ∩ E = ∅` have total edge weight strictly less than
`1 / 2` at termination of the rounding algorithm (`main.tex:444-454`). -/
private theorem sum_pathEdge_lt_half (T : BinaryPhyloTree X) (r : X) {x : Sym2 T.V → ℝ}
    (hx : ∀ e ∈ T.edges, 0 ≤ x e) {E : Finset (Sym2 T.V)} [DecidableEq (Sym2 T.V)]
    (hterm : ∀ e ∈ T.edges, e ∉ E → T.descendantWeight r x E e < 1 / 4)
    {a b : X} (hdisj : Disjoint (T.pathEdgeSet a b) (E : Set (Sym2 T.V))) :
    ∑ e ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).edges.toFinset, x e < 1 / 2 := by
  classical
  let CA : Finset T.V :=
    T.isTree.ancestorFinset (T.leaf r) (T.leaf a) ∩ T.isTree.ancestorFinset (T.leaf r) (T.leaf b)
  have hCA_ne : CA.Nonempty := ⟨T.leaf r, Finset.mem_inter.mpr
    ⟨(T.isTree.mem_ancestorFinset_iff).mpr (T.isTree.isAncestor_root _ _),
     (T.isTree.mem_ancestorFinset_iff).mpr (T.isTree.isAncestor_root _ _)⟩⟩
  obtain ⟨u, huCA, humax⟩ := CA.exists_max_image (fun w ↦ T.graph.dist (T.leaf r) w) hCA_ne
  have hua : T.isTree.IsAncestor (T.leaf r) u (T.leaf a) :=
    (T.isTree.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp huCA).1
  have hub : T.isTree.IsAncestor (T.leaf r) u (T.leaf b) :=
    (T.isTree.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp huCA).2
  have hdisj_legs : ∀ w ∈ (T.isTree.uniquePath u (T.leaf a)).support,
      w ∈ (T.isTree.uniquePath u (T.leaf b)).support → w = u := by
    intro w hwa hwb
    have huw : T.isTree.IsAncestor (T.leaf r) u w := mem_sector_of_mem_uniquePath_desc T r hua hwa
    have hwa' : T.isTree.IsAncestor (T.leaf r) w (T.leaf a) := by
      have happ := T.isTree.uniquePath_append_of_mem_support hua
      change w ∈ (T.isTree.uniquePath (T.leaf r) (T.leaf a)).support
      rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hwa
    have hwb' : T.isTree.IsAncestor (T.leaf r) w (T.leaf b) := by
      have happ := T.isTree.uniquePath_append_of_mem_support hub
      change w ∈ (T.isTree.uniquePath (T.leaf r) (T.leaf b)).support
      rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hwb
    have hwCA : w ∈ CA := Finset.mem_inter.mpr
      ⟨(T.isTree.mem_ancestorFinset_iff).mpr hwa', (T.isTree.mem_ancestorFinset_iff).mpr hwb'⟩
    have hle := humax w hwCA
    by_contra hne
    have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne huw (Ne.symm hne)
    rw [vertexLength_def, vertexLength_def] at hlt
    omega
  have hpath_eq : (T.isTree.uniquePath (T.leaf a) u).append (T.isTree.uniquePath u (T.leaf b)) =
      T.isTree.uniquePath (T.leaf a) (T.leaf b) := by
    apply T.isTree.uniquePath_eq_of_isPath
    rw [Walk.isPath_def, Walk.support_append]
    have hp1 := (T.isTree.uniquePath_isPath (T.leaf a) u).support_nodup
    have hp2 := (T.isTree.uniquePath_isPath u (T.leaf b)).support_nodup
    refine List.nodup_append.mpr ⟨hp1, hp2.tail, fun z hz1 y hy hzy ↦ ?_⟩
    subst hzy
    have hza : z ∈ (T.isTree.uniquePath u (T.leaf a)).support := by
      rw [← T.isTree.uniquePath_reverse (T.leaf a) u, Walk.support_reverse, List.mem_reverse]
      exact hz1
    have hzu := hdisj_legs z hza (List.mem_of_mem_tail hy)
    subst hzu
    have hhead : (T.isTree.uniquePath z (T.leaf b)).support =
        z :: (T.isTree.uniquePath z (T.leaf b)).support.tail := by
      cases hq : T.isTree.uniquePath z (T.leaf b) <;> simp
    rw [hhead, List.nodup_cons] at hp2
    exact hp2.1 hy
  have havoid_ab : ∀ e ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).edges, e ∉ E := by
    intro e he heE
    have he_path : e ∈ T.pathEdgeSet a b := by
      rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
        IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
      exact he
    exact Set.disjoint_left.mp hdisj he_path heE
  have havoid_a : ∀ e ∈ (T.isTree.uniquePath u (T.leaf a)).edges, e ∉ E := by
    intro e he
    apply havoid_ab e
    rw [← hpath_eq, Walk.edges_append, List.mem_append]
    left
    rw [← T.isTree.uniquePath_reverse u (T.leaf a), Walk.edges_reverse, List.mem_reverse]
    exact he
  have havoid_b : ∀ e ∈ (T.isTree.uniquePath u (T.leaf b)).edges, e ∉ E := by
    intro e he
    apply havoid_ab e
    rw [← hpath_eq, Walk.edges_append, List.mem_append]
    exact Or.inr he
  have hsub_edges : (T.isTree.uniquePath (T.leaf a) (T.leaf b)).edges.toFinset ⊆
      (T.isTree.uniquePath u (T.leaf a)).edges.toFinset ∪
      (T.isTree.uniquePath u (T.leaf b)).edges.toFinset := by
    intro e he
    rw [List.mem_toFinset, ← hpath_eq, Walk.edges_append, List.mem_append] at he
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    rcases he with h1 | h2
    · left
      rw [← T.isTree.uniquePath_reverse (T.leaf a) u, Walk.edges_reverse, List.mem_reverse]
      exact h1
    · exact Or.inr h2
  have hnonneg_u : ∀ e ∈ (T.isTree.uniquePath u (T.leaf a)).edges.toFinset ∪
      (T.isTree.uniquePath u (T.leaf b)).edges.toFinset, 0 ≤ x e := by
    intro e he
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he
    rcases he with h | h <;> exact hx e ((T.mem_edges_iff).mpr (Walk.edges_subset_edgeSet _ h))
  have hsum_le : ∑ e ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).edges.toFinset, x e ≤
      ∑ e ∈ (T.isTree.uniquePath u (T.leaf a)).edges.toFinset, x e +
      ∑ e ∈ (T.isTree.uniquePath u (T.leaf b)).edges.toFinset, x e := by
    calc ∑ e ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).edges.toFinset, x e
        ≤ ∑ e ∈ (T.isTree.uniquePath u (T.leaf a)).edges.toFinset ∪
            (T.isTree.uniquePath u (T.leaf b)).edges.toFinset, x e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_edges fun e he _ ↦ hnonneg_u e he
      _ ≤ ∑ e ∈ (T.isTree.uniquePath u (T.leaf a)).edges.toFinset, x e +
          ∑ e ∈ (T.isTree.uniquePath u (T.leaf b)).edges.toFinset, x e :=
          sum_union_le_of_nonneg fun e he ↦ hnonneg_u e (Finset.mem_union_left _
            (Finset.mem_inter.mp he).1)
  have hlt_a := sum_uniquePath_lt_quarter T r hx hterm hua havoid_a
  have hlt_b := sum_uniquePath_lt_quarter T r hx hterm hub havoid_b
  linarith

/-- **Lemma 4.2** (`lem:feasible-solution`, `main.tex:433-436`): If `x` is a feasible fractional
solution of the LP relaxation of (1) and `E` is any rounding output on `(T i₀, r, x)`, then `E`
is a feasible integral solution of ILP (1). -/
theorem feasible_solution (T : ι → BinaryPhyloTree X) (i₀ : ι) (r : X)
    {x : Sym2 (T i₀).V → ℝ} (hx : IsLPFeasible T i₀ x)
    {E : Finset (Sym2 (T i₀).V)} (hout : IsRoundingOutput (T i₀) r x E) :
    IsILPFeasible T i₀ E := by
  classical
  obtain ⟨hx_nn, hx_Q⟩ := isLPFeasible_iff.mp hx
  obtain ⟨hrun, hterm⟩ := isRoundingOutput_iff.mp hout
  have hEsub : E ⊆ (T i₀).edges := (roundingRun_invariant hx_nn hrun).1
  rw [isILPFeasible_iff]
  refine ⟨hEsub, fun Q hQ ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hsum_ge : 1 ≤ ∑ e ∈ (T i₀).quartetEdgeFinset Q, x e := hx_Q Q hQ
  obtain ⟨i, hinc⟩ := mem_incompatibleQuartets_iff.mp hQ
  obtain ⟨hcard4, -⟩ := isIncompatibleQuartet_iff.mp hinc
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four_iff.mp hcard4
  have hcontra : ∀ {p q s t : X}, ({p, q, s, t} : Set X) = {a, b, c, d} →
      (T i₀).HasQuartetSplit p q s t → False := by
    intro p q s t hset hsp
    have hL_eq : (T i₀).quartetEdges {a, b, c, d} =
        (T i₀).pathEdgeSet p q ∪ (T i₀).pathEdgeSet s t := by
      rw [← hset, (T i₀).quartetEdges_eq_of_hasQuartetSplit hsp]
    have hpq_disj : Disjoint ((T i₀).pathEdgeSet p q) (E : Set (Sym2 (T i₀).V)) := by
      rw [Set.disjoint_left]; intro e he heE; exact hnone e heE (by rw [hL_eq]; exact Or.inl he)
    have hst_disj : Disjoint ((T i₀).pathEdgeSet s t) (E : Set (Sym2 (T i₀).V)) := by
      rw [Set.disjoint_left]; intro e he heE; exact hnone e heE (by rw [hL_eq]; exact Or.inr he)
    have hsub : (T i₀).quartetEdgeFinset {a, b, c, d} ⊆
        ((T i₀).isTree.uniquePath ((T i₀).leaf p) ((T i₀).leaf q)).edges.toFinset ∪
        ((T i₀).isTree.uniquePath ((T i₀).leaf s) ((T i₀).leaf t)).edges.toFinset := by
      intro e he
      rw [(T i₀).mem_quartetEdgeFinset_iff, hL_eq, Set.mem_union] at he
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      rcases he with h1 | h2
      · left
        rwa [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, (T i₀).subtree_pair_eq_pathSubgraph,
          IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at h1
      · right
        rwa [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, (T i₀).subtree_pair_eq_pathSubgraph,
          IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at h2
    have hnn_u : ∀ e ∈
        ((T i₀).isTree.uniquePath ((T i₀).leaf p) ((T i₀).leaf q)).edges.toFinset ∪
        ((T i₀).isTree.uniquePath ((T i₀).leaf s) ((T i₀).leaf t)).edges.toFinset, 0 ≤ x e := by
      intro e he
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he
      rcases he with h | h <;>
        exact hx_nn e (((T i₀).mem_edges_iff).mpr (Walk.edges_subset_edgeSet _ h))
    have hle : ∑ e ∈ (T i₀).quartetEdgeFinset {a, b, c, d}, x e ≤
        ∑ e ∈ ((T i₀).isTree.uniquePath ((T i₀).leaf p) ((T i₀).leaf q)).edges.toFinset, x e +
        ∑ e ∈ ((T i₀).isTree.uniquePath ((T i₀).leaf s) ((T i₀).leaf t)).edges.toFinset, x e := by
      calc ∑ e ∈ (T i₀).quartetEdgeFinset {a, b, c, d}, x e
          ≤ ∑ e ∈ ((T i₀).isTree.uniquePath ((T i₀).leaf p) ((T i₀).leaf q)).edges.toFinset ∪
              ((T i₀).isTree.uniquePath ((T i₀).leaf s) ((T i₀).leaf t)).edges.toFinset, x e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnn_u e he
        _ ≤ _ := sum_union_le_of_nonneg fun e he ↦ hnn_u e (Finset.mem_union_left _
            (Finset.mem_inter.mp he).1)
    have h1 := sum_pathEdge_lt_half (T i₀) r hx_nn hterm hpq_disj
    have h2 := sum_pathEdge_lt_half (T i₀) r hx_nn hterm hst_disj
    linarith
  rcases (T i₀).exists_quartetSplit hab hac had hbc hbd hcd with hs | hs | hs
  · exact hcontra rfl hs
  · exact hcontra (by ext z; simp; tauto) hs
  · exact hcontra (by ext z; simp; tauto) hs

/-- **Integer-exactness of near-optimal LP rounding**: if `x` is ANY feasible fractional solution
of (1) satisfying `lpObj (T i₀) x < (E_opt.card : ℝ) + 1 / 4` (for instance, an exact optimal
solution, or a `(1 + ε)`-approximate LP solution with additive error `< 1 / 4`), then any
rounding output `E` of `x` yields an agreement forest `ℱ_E` of `T` whose component count is at
most `4` times that of any agreement forest `F'` of `T`. -/
theorem four_approx_of_near_optimal_lp (T : ι → BinaryPhyloTree X) (i₀ : ι) (r : X)
    {x : Sym2 (T i₀).V → ℝ} (hx : IsLPFeasible T i₀ x)
    {E_opt : Finset (Sym2 (T i₀).V)} (hopt : IsILPOptimal T i₀ E_opt)
    (hnear : lpObj (T i₀) x < (E_opt.card : ℝ) + 1 / 4)
    {E : Finset (Sym2 (T i₀).V)} (hout : IsRoundingOutput (T i₀) r x E) :
    IsAgreementForest T ((T i₀).partitionOfEdges E) ∧
      E.card ≤ 4 * E_opt.card ∧
      ∀ F' : Finpartition (Set.univ : Set X), IsAgreementForest T F' →
        ((T i₀).partitionOfEdges E).parts.card ≤ 4 * F'.parts.card := by
  have hfeas : IsILPFeasible T i₀ E := feasible_solution T i₀ r hx hout
  have hEsub : E ⊆ (T i₀).edges := (isILPFeasible_iff.mp hfeas).1
  have haf : IsAgreementForest T ((T i₀).partitionOfEdges E) :=
    (ilp_feasible_iff_agreementForest T i₀ hEsub).mp hfeas
  have hratio : (E.card : ℝ) ≤ 4 * lpObj (T i₀) x :=
    approximation_ratio (T i₀) r (isLPFeasible_iff.mp hx).1 (isRoundingOutput_iff.mp hout).1
  have hE_le : E.card ≤ 4 * E_opt.card := by
    have hlt_real : (E.card : ℝ) < (4 * E_opt.card + 1 : ℕ) := by
      push_cast; linarith
    have hlt_nat : E.card < 4 * E_opt.card + 1 := Nat.cast_lt.mp hlt_real
    omega
  refine ⟨haf, hE_le, fun F' hF' ↦ ?_⟩
  have hopt_sub : E_opt ⊆ (T i₀).edges := (isILPFeasible_iff.mp (isILPOptimal_iff.mp hopt).1).1
  obtain ⟨hmaf, hcard_eq⟩ := (ilp_optimal_iff_maf T i₀ hopt_sub).mp hopt
  have hpos : 0 < ((T i₀).partitionOfEdges E_opt).parts.card :=
    (T i₀).card_partitionOfEdges_pos E_opt
  have hopt_le_F' : ((T i₀).partitionOfEdges E_opt).parts.card ≤ F'.parts.card :=
    (isMaxAgreementForest_iff.mp hmaf).2 F' hF'
  have hparts_le : ((T i₀).partitionOfEdges E).parts.card ≤ E.card + 1 :=
    (T i₀).card_partitionOfEdges_le hEsub
  omega

end RoundingAnalysis

/-! ### Exact LP Optimum Existence and Lemma 5.1 (`lem:fractional-solution`) -/

section LPOptAndLemma51

open Matrix

variable {X : Type u} {ι : Type*}

/-- **Lemma 5.1** (`lem:fractional-solution`, `main.tex:496-500`): For any family `T` of binary
phylogenetic trees on `X`, there exists a feasible fractional solution `x` of the LP relaxation
of (1) with objective value `lpObj (T i₀) x = (Nat.card X : ℝ) / 4`. -/
theorem exists_fractional_solution_div_four (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    ∃ x : Sym2 (T i₀).V → ℝ, IsLPFeasible T i₀ x ∧ lpObj (T i₀) x = (Nat.card X : ℝ) / 4 := by
  classical
  let T₁ := T i₀
  have := T₁.finite_V
  have := T₁.finite_X
  have h2 : 2 ≤ Nat.card X := by
    have := T₁.two_le_ncard_univ; rwa [Set.ncard_univ] at this
  by_cases hn2 : Nat.card X = 2
  · let x : Sym2 T₁.V → ℝ := fun e ↦ if e ∈ T₁.edges then 1 / 2 else 0
    refine ⟨x, ?_, ?_⟩
    · rw [isLPFeasible_iff]
      refine ⟨fun e _ ↦ by dsimp only [x]; split_ifs <;> norm_num, fun Q hQ ↦ ?_⟩
      exfalso
      obtain ⟨i, hinc⟩ := mem_incompatibleQuartets_iff.mp hQ
      have h4 := (isIncompatibleQuartet_iff.mp hinc).1
      have hle : Q.ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ Q) (Set.toFinite _)
      rw [Set.ncard_univ, hn2, h4] at hle
      omega
    · have hcard1 : T₁.edges.card = 1 := by
        have := T₁.card_edges_eq; omega
      rw [lpObj_eq_sum]
      calc ∑ e ∈ T₁.edges, x e = ∑ _e ∈ T₁.edges, (1 / 2 : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by simp only [x, he, ↓reduceIte]
        _ = (T₁.edges.card : ℝ) * (1 / 2) := by simp
        _ = (Nat.card X : ℝ) / 4 := by rw [hcard1, hn2]; norm_num
  · have h3 : 3 ≤ Nat.card X := by omega
    have hno_leaf_adj : ∀ a b : X, ¬ T₁.graph.Adj (T₁.leaf a) (T₁.leaf b) := by
      intro a b hab
      have hdega : T₁.graph.neighborSet (T₁.leaf a) = {T₁.leaf b} := by
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₁.ncard_neighborSet_leaf a)
        have hm : T₁.leaf b ∈ T₁.graph.neighborSet (T₁.leaf a) := hab
        rw [hz, Set.mem_singleton_iff] at hm; rwa [← hm] at hz
      have hdegb : T₁.graph.neighborSet (T₁.leaf b) = {T₁.leaf a} := by
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₁.ncard_neighborSet_leaf b)
        have hm : T₁.leaf a ∈ T₁.graph.neighborSet (T₁.leaf b) := hab.symm
        rw [hz, Set.mem_singleton_iff] at hm; rwa [← hm] at hz
      have hsub : (Set.univ : Set X) ⊆ {a, b} := by
        intro z _
        by_contra hnot
        have hza : z ≠ a := fun h ↦ hnot (Or.inl h)
        have hzb : z ≠ b := fun h ↦ hnot (Or.inr h)
        let p := T₁.isTree.uniquePath (T₁.leaf a) (T₁.leaf z)
        have hne : T₁.leaf a ≠ T₁.leaf z := fun h ↦ hza (T₁.leaf.injective h.symm)
        have hp1 : p.snd = T₁.leaf b := by
          have hm : p.snd ∈ T₁.graph.neighborSet (T₁.leaf a) := p.adj_snd (Walk.not_nil_of_ne hne)
          rw [hdega, Set.mem_singleton_iff] at hm; exact hm
        have hp_pos : 0 < p.length := by
          rw [T₁.isTree.uniquePath_length_eq_dist]; exact T₁.isTree.connected.pos_dist_of_ne hne
        have hlen2 : 2 ≤ p.length := by
          by_contra hlt
          have h1 : p.length = 1 := by omega
          have hget : p.snd = T₁.leaf z := by
            have := Walk.getVert_length p; rw [h1] at this; exact this
          exact hzb (T₁.leaf.injective (hget.symm.trans hp1))
        have hp2 : p.getVert 2 = T₁.leaf a := by
          have h12 : T₁.graph.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
          have hp1' : p.getVert 1 = T₁.leaf b := hp1
          rw [hp1'] at h12
          have hm : p.getVert 2 ∈ T₁.graph.neighborSet (T₁.leaf b) := h12
          rw [hdegb, Set.mem_singleton_iff] at hm; exact hm
        have hnd := (T₁.isTree.uniquePath_isPath (T₁.leaf a) (T₁.leaf z)).support_nodup
        have e0 : p.support[0]'(by rw [Walk.length_support]; omega) = T₁.leaf a := by simp [p]
        have e2 : p.support[2]'(by rw [Walk.length_support]; omega) = T₁.leaf a :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm.trans hp2
        have := (List.Nodup.getElem_inj_iff hnd).mp (e0.trans e2.symm); omega
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 : ({a, b} : Set X).ncard ≤ 2 :=
        (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])
      rw [Set.ncard_univ] at hle; omega
    let leafNbr (v : X) : T₁.V :=
      (Set.nonempty_of_ncard_ne_zero (by rw [T₁.ncard_neighborSet_leaf v]; omega)).some
    have hleafNbr_adj : ∀ v : X, T₁.graph.Adj (T₁.leaf v) (leafNbr v) := fun v ↦
      (Set.nonempty_of_ncard_ne_zero (by rw [T₁.ncard_neighborSet_leaf v]; omega)).some_mem
    have hleafNbr_uniq : ∀ (v : X) (w : T₁.V), T₁.graph.Adj (T₁.leaf v) w → w = leafNbr v := by
      intro v w hvw
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₁.ncard_neighborSet_leaf v)
      have h1 : w ∈ T₁.graph.neighborSet (T₁.leaf v) := hvw
      have h2 : leafNbr v ∈ T₁.graph.neighborSet (T₁.leaf v) := hleafNbr_adj v
      rw [hz, Set.mem_singleton_iff] at h1 h2
      exact h1.trans h2.symm
    let leafEdge (v : X) : Sym2 T₁.V := s(T₁.leaf v, leafNbr v)
    have hleafEdge_mem : ∀ v : X, leafEdge v ∈ T₁.edges := fun v ↦
      (T₁.mem_edges_iff).mpr (hleafNbr_adj v)
    have hleafEdge_inj : Function.Injective leafEdge := by
      intro v w hvw
      rcases Sym2.eq_iff.mp hvw with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact T₁.leaf.injective h1
      · exfalso
        have hadj : T₁.graph.Adj (T₁.leaf w) (T₁.leaf v) := h1 ▸ hleafNbr_adj w
        exact hno_leaf_adj w v hadj
    have hleafEdge_on_path : ∀ {v w : X}, v ≠ w → leafEdge v ∈ T₁.pathEdgeSet v w := by
      intro v w hvw
      let p := T₁.isTree.uniquePath (T₁.leaf v) (T₁.leaf w)
      have hne : T₁.leaf v ≠ T₁.leaf w := fun h ↦ hvw (T₁.leaf.injective h)
      have hlen : 0 < p.length := by
        rw [T₁.isTree.uniquePath_length_eq_dist]; exact T₁.isTree.connected.pos_dist_of_ne hne
      have hsnd : p.snd = leafNbr v := hleafNbr_uniq v p.snd (p.adj_snd (Walk.not_nil_of_ne hne))
      have he_mem : leafEdge v ∈ p.edges := by
        have hstep : T₁.isTree.uniquePath (T₁.leaf v) (T₁.leaf w) =
            Walk.cons (hleafNbr_adj v) (T₁.isTree.uniquePath (leafNbr v) (T₁.leaf w)) := by
          have hsnd_mem : leafNbr v ∈ p.support := hsnd ▸ Walk.getVert_mem_support p 1
          have happ := T₁.isTree.uniquePath_append_of_mem_support hsnd_mem
          have h1 : T₁.isTree.uniquePath (T₁.leaf v) (leafNbr v) =
              Walk.cons (hleafNbr_adj v) Walk.nil :=
            (T₁.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
              (by simp [(hleafNbr_adj v).ne]))).symm
          rw [← happ, h1]; rfl
        change leafEdge v ∈ (T₁.isTree.uniquePath (T₁.leaf v) (T₁.leaf w)).edges
        rw [hstep]
        simp [leafEdge]
      rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T₁.subtree_pair_eq_pathSubgraph,
        IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
      exact he_mem
    let _ : Fintype X := Fintype.ofFinite X
    let leafEdges : Finset (Sym2 T₁.V) := Finset.univ.image leafEdge
    have hleafEdges_sub : leafEdges ⊆ T₁.edges := by
      intro e he
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp he
      exact hleafEdge_mem v
    let x : Sym2 T₁.V → ℝ := fun e ↦ if e ∈ leafEdges then 1 / 4 else 0
    refine ⟨x, ?_, ?_⟩
    · rw [isLPFeasible_iff]
      refine ⟨fun e _ ↦ by dsimp only [x]; split_ifs <;> norm_num, fun Q hQ ↦ ?_⟩
      obtain ⟨i, hinc⟩ := mem_incompatibleQuartets_iff.mp hQ
      obtain ⟨h4, -⟩ := isIncompatibleQuartet_iff.mp hinc
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four_iff.mp h4
      have hsum_ge : ∀ {p q s t : X}, ({p, q, s, t} : Set X) = {a, b, c, d} →
          T₁.HasQuartetSplit p q s t → 1 ≤ ∑ e ∈ T₁.quartetEdgeFinset {a, b, c, d}, x e := by
        intro p q s t hset hsp
        obtain ⟨hpq, hps, hpt, hqs, hqt, hst, -⟩ := T₁.hasQuartetSplit_iff.mp hsp
        have hL_eq : T₁.quartetEdges {a, b, c, d} = T₁.pathEdgeSet p q ∪ T₁.pathEdgeSet s t := by
          rw [← hset, T₁.quartetEdges_eq_of_hasQuartetSplit hsp]
        let S4 : Finset (Sym2 T₁.V) := {leafEdge p, leafEdge q, leafEdge s, leafEdge t}
        have hS4_sub : S4 ⊆ T₁.quartetEdgeFinset {a, b, c, d} := by
          intro e he
          rw [T₁.mem_quartetEdgeFinset_iff, hL_eq, Set.mem_union]
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact Or.inl (hleafEdge_on_path hpq)
          · exact Or.inl (by rw [T₁.pathEdgeSet_symm]; exact hleafEdge_on_path hpq.symm)
          · exact Or.inr (hleafEdge_on_path hst)
          · exact Or.inr (by rw [T₁.pathEdgeSet_symm]; exact hleafEdge_on_path hst.symm)
        have hS4_card : S4.card = 4 := by
          simp only [S4]
          rw [Finset.card_insert_of_notMem (by
              simp [hleafEdge_inj.eq_iff, hpq, hps, hpt]),
            Finset.card_insert_of_notMem (by
              simp [hleafEdge_inj.eq_iff, hqs, hqt]),
            Finset.card_pair (fun h ↦ hst (hleafEdge_inj h))]
        have hS4_sum : ∑ e ∈ S4, x e = 1 := by
          have hall : ∀ e ∈ S4, x e = 1 / 4 := by
            intro e he
            have hm : e ∈ leafEdges := by
              simp only [S4, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl <;>
                exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            simp [x, hm]
          rw [Finset.sum_congr rfl hall, Finset.sum_const, hS4_card]
          norm_num
        calc (1 : ℝ) = ∑ e ∈ S4, x e := hS4_sum.symm
          _ ≤ ∑ e ∈ T₁.quartetEdgeFinset {a, b, c, d}, x e :=
              Finset.sum_le_sum_of_subset_of_nonneg hS4_sub fun e _ _ ↦ by
                dsimp only [x]; split_ifs <;> norm_num
      rcases T₁.exists_quartetSplit hab hac had hbc hbd hcd with hs | hs | hs
      · exact hsum_ge rfl hs
      · exact hsum_ge (by ext z; simp; tauto) hs
      · exact hsum_ge (by ext z; simp; tauto) hs
    · rw [lpObj_eq_sum]
      calc ∑ e ∈ T₁.edges, x e
          = ∑ e ∈ T₁.edges.filter (· ∈ leafEdges), (1 / 4 : ℝ) := by
              rw [Finset.sum_filter]
        _ = ∑ _e ∈ leafEdges, (1 / 4 : ℝ) := by
              congr 1; ext e
              simp only [Finset.mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hleafEdges_sub h, h⟩⟩
        _ = (leafEdges.card : ℝ) * (1 / 4) := by simp
        _ = (Nat.card X : ℝ) / 4 := by
              rw [Finset.card_image_of_injective _ hleafEdge_inj, Finset.card_univ,
                ← Nat.card_eq_fintype_card]
              ring

/-- Existence of an exact optimal fractional solution of the LP relaxation of (1), deduced from
linear programming strong duality
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`). -/
theorem exists_lpOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    ∃ x : Sym2 (T i₀).V → ℝ, IsLPOptimal T i₀ x := by
  classical
  have := (T i₀).finite_V
  have := (T i₀).finite_X
  let EIdx := {e : Sym2 (T i₀).V // e ∈ (T i₀).edges}
  let QIdx := {Q : Set X // Q ∈ incompatibleQuartets T i₀}
  let _ : Fintype EIdx := Fintype.ofFinite EIdx
  let _ : Fintype QIdx := Fintype.ofFinite QIdx
  let A : Matrix EIdx QIdx ℝ := Matrix.of fun e Q ↦
    if e.1 ∈ (T i₀).quartetEdgeFinset Q.1 then 1 else 0
  let b : EIdx → ℝ := fun _ ↦ 1
  let c : QIdx → ℝ := fun _ ↦ 1
  have hP : ∃ u : QIdx → ℝ, 0 ≤ u ∧ A *ᵥ u ≤ b := by
    refine ⟨0, le_rfl, ?_⟩
    intro e
    simp [b]
  obtain ⟨x₀, hx₀, -⟩ := exists_fractional_solution_div_four T i₀
  have huniv : (Finset.univ : Finset EIdx) = (T i₀).edges.attach := by
    ext e
    exact iff_of_true (Finset.mem_univ e) (Finset.mem_attach _ e)
  have hx_sumQ : ∀ (z : Sym2 (T i₀).V → ℝ) (Q : QIdx),
      ((fun e : EIdx ↦ z e.1) ᵥ* A) Q = ∑ e ∈ (T i₀).quartetEdgeFinset Q.1, z e := by
    intro z Q
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [huniv, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hsub := (T i₀).quartetEdgeFinset_subset_edges Q.1
    refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩
    · intro _ _; rfl
  have hD : ∃ y : EIdx → ℝ, 0 ≤ y ∧ c ≤ y ᵥ* A := by
    refine ⟨fun e ↦ x₀ e.1, fun e ↦ (isLPFeasible_iff.mp hx₀).1 e.1 e.2, fun Q ↦ ?_⟩
    rw [hx_sumQ x₀ Q]
    exact (isLPFeasible_iff.mp hx₀).2 Q.1 Q.2
  obtain ⟨v, -, hleast⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  obtain ⟨⟨y, ⟨hy_nn, hy_c⟩, hy_val⟩, hmin⟩ := hleast
  dsimp only at hy_val
  let x : Sym2 (T i₀).V → ℝ := fun e ↦ if h : e ∈ (T i₀).edges then y ⟨e, h⟩ else 0
  have hx_dot : ∀ y' : EIdx → ℝ, y' ⬝ᵥ b = ∑ e : EIdx, y' e := by
    intro y'; simp [dotProduct, b]
  have hx_obj : lpObj (T i₀) x = y ⬝ᵥ b := by
    rw [lpObj_eq_sum, hx_dot, huniv, ← Finset.sum_attach (T i₀).edges]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [x, e.2, ↓reduceDIte]
  refine ⟨x, isLPOptimal_iff.mpr ⟨isLPFeasible_iff.mpr ⟨?_, ?_⟩, fun x' hx' ↦ ?_⟩⟩
  · intro e he; simp only [x, he, ↓reduceDIte]; exact hy_nn ⟨e, he⟩
  · intro Q hQ
    have h1 : (fun e : EIdx ↦ x e.1) = y := by
      ext e; simp only [x, e.2, ↓reduceDIte, Subtype.coe_eta]
    have h2 := hy_c ⟨Q, hQ⟩
    rw [← h1, hx_sumQ] at h2
    exact h2
  · let y' : EIdx → ℝ := fun e ↦ x' e.1
    have hy'_nn : 0 ≤ y' := fun e ↦ (isLPFeasible_iff.mp hx').1 e.1 e.2
    have hy'_c : c ≤ y' ᵥ* A := fun Q ↦ by
      rw [hx_sumQ x' Q]; exact (isLPFeasible_iff.mp hx').2 Q.1 Q.2
    have hle : v ≤ y' ⬝ᵥ b := hmin ⟨y', ⟨hy'_nn, hy'_c⟩, rfl⟩
    rw [hx_obj, hy_val]
    refine hle.trans (le_of_eq ?_)
    rw [hx_dot, huniv, lpObj_eq_sum, ← Finset.sum_attach (T i₀).edges]

/-- `ilpOptVal T i₀` equals `E.card` for any optimal ILP solution `E`. -/
theorem ilpOptVal_eq_of_isILPOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι)
    {E : Finset (Sym2 (T i₀).V)} (hopt : IsILPOptimal T i₀ E) :
    ilpOptVal T i₀ = (E.card : ℝ) := by
  rw [ilpOptVal_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨E, (isILPOptimal_iff.mp hopt).1, rfl⟩, ?_⟩
  rintro _ ⟨E', hE', rfl⟩
  dsimp only
  exact_mod_cast (isILPOptimal_iff.mp hopt).2 E' hE'

/-- `lpOptVal T i₀` equals `lpObj (T i₀) x` for any optimal LP solution `x`. -/
theorem lpOptVal_eq_of_isLPOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι)
    {x : Sym2 (T i₀).V → ℝ} (hopt : IsLPOptimal T i₀ x) :
    lpOptVal T i₀ = lpObj (T i₀) x := by
  rw [lpOptVal_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨x, (isLPOptimal_iff.mp hopt).1, rfl⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact (isLPOptimal_iff.mp hopt).2 x' hx'

/-- Universal LP upper bound from Lemma 5.1: `lpOptVal T i₀ ≤ Nat.card X / 4`. -/
theorem lpOptVal_le_card_div_four (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    lpOptVal T i₀ ≤ (Nat.card X : ℝ) / 4 := by
  obtain ⟨xOpt, hxOpt⟩ := exists_lpOptimal T i₀
  obtain ⟨x, hx, hxval⟩ := exists_fractional_solution_div_four T i₀
  rw [lpOptVal_eq_of_isLPOptimal T i₀ hxOpt, ← hxval]
  exact (isLPOptimal_iff.mp hxOpt).2 x hx

/-- Every optimal LP solution has nonnegative objective value. -/
theorem lpOptVal_nonneg (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    0 ≤ lpOptVal T i₀ := by
  obtain ⟨xOpt, hxOpt⟩ := exists_lpOptimal T i₀
  rw [lpOptVal_eq_of_isLPOptimal T i₀ hxOpt, lpObj_eq_sum]
  exact Finset.sum_nonneg fun e he ↦ (isLPFeasible_iff.mp (isLPOptimal_iff.mp hxOpt).1).1 e he

/-- The optimal integral objective value is at most `4` times the optimal fractional objective
value (upper bound on the integrality gap from Lemmas 4.1 and 4.2). -/
theorem ilpOptVal_le_four_mul_lpOptVal (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    ilpOptVal T i₀ ≤ 4 * lpOptVal T i₀ := by
  obtain ⟨xOpt, hxOpt⟩ := exists_lpOptimal T i₀
  obtain ⟨EOpt, hEOpt⟩ := exists_ilpOptimal T i₀
  obtain ⟨r⟩ := (T i₀).nonempty_X
  have hxOpt_feas := (isLPOptimal_iff.mp hxOpt).1
  obtain ⟨E, hEout⟩ := exists_roundingOutput (T i₀) r (isLPFeasible_iff.mp hxOpt_feas).1
  have hEfeas := feasible_solution T i₀ r hxOpt_feas hEout
  have hle1 : (EOpt.card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast (isILPOptimal_iff.mp hEOpt).2 E hEfeas
  have hle2 : (E.card : ℝ) ≤ 4 * lpObj (T i₀) xOpt :=
    approximation_ratio (T i₀) r (isLPFeasible_iff.mp hxOpt_feas).1
      (isRoundingOutput_iff.mp hEout).1
  rw [ilpOptVal_eq_of_isILPOptimal T i₀ hEOpt, lpOptVal_eq_of_isLPOptimal T i₀ hxOpt]
  linarith

end LPOptAndLemma51

end Papers.arxiv_2409_08440
