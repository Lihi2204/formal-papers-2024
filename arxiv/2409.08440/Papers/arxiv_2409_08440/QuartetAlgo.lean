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

public import Papers.arxiv_2409_08440.GraphAlgo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Polynomial-Time Quartet Extraction and Forest Partitioning

This module implements polynomial-time algorithms for incompatible-quartet edge-mask enumeration
and leaf-partition extraction on adjacency-matrix representations of unrooted binary phylogenetic
trees, together with their exact graph-theoretic specifications:

* `parentOf` / `parentOf_eq_treeParent`: parent vertex in a leaf-rooted binary phylogenetic tree.
* `quartetType` / `quartetType_spec`: Buneman four-point quartet split classifier.
* `isEdgeOnPath`, `quartetMask`, `incompatibleMasks` / `incompatibleMasks_spec`: exact edge masks
  of all incompatible quartets of a tree family relative to `T₀`.
* `edgeDeletedMat`, `extractPartitionAlgo` / `extractPartitionAlgo_spec`: exact leaf-partition
  components of `T₀ - E`.
* `computableInPolyTime_incompatibleMasks`, `computableInPolyTime_extractPartitionAlgo`:
  multi-tape Turing-machine polynomial-time certificates.
-/

namespace Papers.arxiv_2409_08440

open SimpleGraph Turing.MultiTapeTM

public section

/-! ### 1. Tree Parent, Quartet Classifier, Path-Edge Masks, and Incompatible Quartets -/

/-- Parent vertex of `v ≠ 0` in the tree rooted at `0`, computed from `mat` and distance table
`D`. -/
@[expose] def parentOf (m : ℕ) (mat : List (List Bool)) (D : List (List ℕ)) (v : ℕ) : ℕ :=
  ((List.range m).filter fun u ↦
    getD2Bool mat u v && (getD2Nat D 0 u m + 1 == getD2Nat D 0 v m)).headD 0

/-- For every non-root vertex `v ≠ 0` of a valid tree matrix, `parentOf` returns the exact
`treeParent 0 v`. -/
theorem parentOf_eq_treeParent {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {v : Fin (2 * n - 2)} (hv : v ≠ ⟨0, by have := h.hn; omega⟩) :
    parentOf (2 * n - 2) mat (distTable (2 * n - 2) mat) v.1 =
      ((phyloOfAdjMat n mat h).isTree.treeParent ⟨0, by have := h.hn; omega⟩ v).1 := by
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat h
  let r : Fin m := ⟨0, by have := h.hn; omega⟩
  let D := distTable m mat
  let p := T.isTree.treeParent r v
  have hp_child : T.isTree.IsChild r p v := T.isTree.isChild_treeParent hv
  obtain ⟨hp_adj, hp_dist⟩ := T.isTree.isChild_iff_adj_and_dist_eq.mp hp_child
  have hpred : ∀ u : ℕ, u < m →
      ((getD2Bool mat u v.1 && (getD2Nat D 0 u m + 1 == getD2Nat D 0 v.1 m)) = true ↔
        u = p.1) := by
    intro u hu
    let uf : Fin m := ⟨u, hu⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [← h.adj_iff (u := uf) (v := v), distTable_eq_dist h r uf, distTable_eq_dist h r v]
    constructor
    · rintro ⟨hadj, hdist⟩
      have hch : T.isTree.IsChild r uf v :=
        T.isTree.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist.symm⟩
      exact congrArg Fin.val (T.isTree.isAncestor_treeParent_of_isChild hch).symm
    · intro heq
      have huf : uf = p := Fin.ext heq
      rw [huf]
      exact ⟨hp_adj, hp_dist.symm⟩
  let pred : ℕ → Bool := fun u ↦
    getD2Bool mat u v.1 && (getD2Nat D 0 u m + 1 == getD2Nat D 0 v.1 m)
  have hfilt : (List.range m).filter pred = [p.1] := by
    have hmem : p.1 ∈ (List.range m).filter pred :=
      List.mem_filter.mpr ⟨List.mem_range.mpr p.2, (hpred p.1 p.2).mpr rfl⟩
    have hnd : ((List.range m).filter pred).Nodup :=
      List.Nodup.filter _ List.nodup_range
    cases hlist : (List.range m).filter pred with
    | nil => rw [hlist] at hmem; cases hmem
    | cons x xs =>
      have hx : x = p.1 := by
        have hxmem : x ∈ (List.range m).filter pred := by rw [hlist]; simp
        obtain ⟨hxr, hxp⟩ := List.mem_filter.mp hxmem
        exact (hpred x (List.mem_range.mp hxr)).mp hxp
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        exfalso
        have hymem : y ∈ (List.range m).filter pred := by rw [hlist]; simp
        obtain ⟨hyr, hyp⟩ := List.mem_filter.mp hymem
        have hy : y = p.1 := (hpred y (List.mem_range.mp hyr)).mp hyp
        rw [hlist, hy] at hnd
        simp at hnd
  unfold parentOf
  rw [hfilt]
  rfl

/-- Quartet split classifier on 4 distinct leaves `(a, b, c, d)` using Buneman's four-point
condition on distance table `D`: `0` for `ab|cd`, `1` for `ac|bd`, `2` for `ad|bc`. -/
@[expose] def quartetType (m : ℕ) (D : List (List ℕ)) (a b c d : ℕ) : ℕ :=
  let s1 := getD2Nat D a b m + getD2Nat D c d m
  let s2 := getD2Nat D a c m + getD2Nat D b d m
  if s1 < s2 then 0 else if s2 < s1 then 1 else 2

/-- Exact specification of `quartetType` on a valid phylogenetic tree matrix. -/
theorem quartetType_spec {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let T := phyloOfAdjMat n mat h
    let t := quartetType (2 * n - 2) (distTable (2 * n - 2) mat) a.1 b.1 c.1 d.1
    (t = 0 ↔ T.HasQuartetSplit a b c d) ∧
    (t = 1 ↔ T.HasQuartetSplit a c b d) ∧
    (t = 2 ↔ T.HasQuartetSplit a d b c) := by
  dsimp only
  let T := phyloOfAdjMat n mat h
  let D := distTable (2 * n - 2) mat
  have hd : ∀ x y : Fin n, getD2Nat D x.1 y.1 (2 * n - 2) = T.graph.dist (T.leaf x) (T.leaf y) :=
    fun x y ↦ distTable_eq_dist h (T.leaf x) (T.leaf y)
  have h0_of : T.HasQuartetSplit a b c d →
      quartetType (2 * n - 2) D a.1 b.1 c.1 d.1 = 0 := by
    intro hsp
    have hlt := (T.dist_add_dist_lt_and_cross_eq hsp).1
    unfold quartetType
    rw [hd a b, hd c d, hd a c, hd b d]
    simp [hlt]
  have h1_of : T.HasQuartetSplit a c b d →
      quartetType (2 * n - 2) D a.1 b.1 c.1 d.1 = 1 := by
    intro hsp
    have hlt := (T.dist_add_dist_lt_and_cross_eq hsp).1
    unfold quartetType
    rw [hd a b, hd c d, hd a c, hd b d]
    have hnot : ¬ (T.graph.dist (T.leaf a) (T.leaf b) + T.graph.dist (T.leaf c) (T.leaf d) <
        T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d)) := by omega
    simp [hnot, hlt]
  have h2_of : T.HasQuartetSplit a d b c →
      quartetType (2 * n - 2) D a.1 b.1 c.1 d.1 = 2 := by
    intro hsp
    have heq := (T.dist_add_dist_lt_and_cross_eq hsp).2
    unfold quartetType
    rw [hd a b, hd c d, hd a c, hd b d]
    have hcomm := T.graph.dist_comm (u := T.leaf c) (v := T.leaf d)
    have hcomm2 := T.graph.dist_comm (u := T.leaf b) (v := T.leaf d)
    have heq' : T.graph.dist (T.leaf a) (T.leaf b) + T.graph.dist (T.leaf c) (T.leaf d) =
        T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d) := by omega
    simp [heq']
  rcases T.exists_quartetSplit hab hac had hbc hbd hcd with hsp | hsp | hsp
  · have ht := h0_of hsp
    dsimp only [D] at ht
    have hnot := T.not_hasQuartetSplit_swap hsp
    exact ⟨⟨fun _ ↦ hsp, fun _ ↦ ht⟩,
      ⟨fun h1 ↦ by omega, fun h1 ↦ (hnot.1 h1).elim⟩,
      ⟨fun h2 ↦ by omega, fun h2 ↦ (hnot.2 h2).elim⟩⟩
  · have ht := h1_of hsp
    dsimp only [D] at ht
    have hnot := T.not_hasQuartetSplit_swap hsp
    refine ⟨⟨fun h0 ↦ by omega, fun h0 ↦ (hnot.1 h0).elim⟩,
      ⟨fun _ ↦ hsp, fun _ ↦ ht⟩,
      ⟨fun h2 ↦ by omega, fun h2 ↦ (hnot.2 h2.symm_right).elim⟩⟩
  · have ht := h2_of hsp
    dsimp only [D] at ht
    have hnot := T.not_hasQuartetSplit_swap hsp
    refine ⟨⟨fun h0 ↦ by omega, fun h0 ↦ (hnot.1 h0.symm_right).elim⟩,
      ⟨fun h1 ↦ by omega, fun h1 ↦ (hnot.2 h1.symm_right).elim⟩,
      ⟨fun _ ↦ hsp, fun _ ↦ ht⟩⟩

/-- Exact distance test for whether edge `e` (between `e + 1` and `parentOf (e + 1)`) lies on
the unique path between `a` and `b` in the tree. -/
@[expose] def isEdgeOnPath (m : ℕ) (mat : List (List Bool)) (D : List (List ℕ))
    (a b e : ℕ) : Bool :=
  let v := e + 1
  let u := parentOf m mat D v
  let dab := getD2Nat D a b m
  (getD2Nat D a u m + 1 + getD2Nat D v b m == dab) ||
    (getD2Nat D a v m + 1 + getD2Nat D u b m == dab)

private lemma mem_uniquePath_edges_iff_dist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a b u v : V} (huv : G.Adj u v) :
    s(u, v) ∈ (hT.uniquePath a b).edges ↔
      G.dist a u + 1 + G.dist v b = G.dist a b ∨ G.dist a v + 1 + G.dist u b = G.dist a b := by
  classical
  constructor
  · intro hmem
    have hwalk : ∀ {x y : V} (p : G.Walk x y), p.IsPath → s(u, v) ∈ p.edges →
        G.dist x u + 1 + G.dist v y = p.length ∨ G.dist x v + 1 + G.dist u y = p.length := by
      intro x y p hp hmemp
      induction p with
      | nil => cases hmemp
      | @cons x w y hxw q ih =>
        have hq : q.IsPath := hp.of_cons
        have hq_len : q.length = G.dist w y := by
          have heq := (hT.existsUnique_path w y).unique hq (hT.uniquePath_isPath w y)
          rw [heq, hT.uniquePath_length_eq_dist]
        rcases List.mem_cons.mp hmemp with heq | htail
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; simp [hq_len]; omega
          · right; simp [hq_len]; omega
        · have hx_not : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
          have hdist_x : ∀ z ∈ q.support, G.dist x z = G.dist w z + 1 := by
            intro z hz
            let qz := q.takeUntil z hz
            have hqz : qz.IsPath := hq.takeUntil hz
            have hcz : (Walk.cons hxw qz).IsPath :=
              Walk.IsPath.cons hqz fun hmem' ↦
                hx_not (Walk.support_takeUntil_subset_support q hz hmem')
            have he1 := (hT.existsUnique_path x z).unique hcz (hT.uniquePath_isPath x z)
            have he2 := (hT.existsUnique_path w z).unique hqz (hT.uniquePath_isPath w z)
            rw [← hT.uniquePath_length_eq_dist x z, ← he1, Walk.length_cons,
              ← hT.uniquePath_length_eq_dist w z, ← he2]
          have hu_supp : u ∈ q.support := Walk.fst_mem_support_of_mem_edges _ htail
          have hv_supp : v ∈ q.support := Walk.snd_mem_support_of_mem_edges _ htail
          rcases ih hq htail with h1 | h2
          · left; rw [hdist_x u hu_supp, Walk.length_cons]; omega
          · right; rw [hdist_x v hv_supp, Walk.length_cons]; omega
    have hres := hwalk (hT.uniquePath a b) (hT.uniquePath_isPath a b) hmem
    rwa [hT.uniquePath_length_eq_dist] at hres
  · intro hor
    have haux : ∀ {x y : V}, G.Adj x y → G.dist a x + 1 + G.dist y b = G.dist a b →
        s(x, y) ∈ (hT.uniquePath a b).edges := by
      intro x y hxy hsum
      let p : G.Walk a b :=
        (hT.uniquePath a x).append (Walk.cons hxy (hT.uniquePath y b))
      have hplen : p.length = G.dist a b := by
        simp only [p, Walk.length_append, Walk.length_cons, hT.uniquePath_length_eq_dist]
        omega
      have hp_path : p.IsPath := p.isPath_of_length_eq_dist hplen
      have heq := (hT.existsUnique_path a b).unique hp_path (hT.uniquePath_isPath a b)
      rw [← heq]
      simp [p]
    rcases hor with h1 | h2
    · exact haux huv h1
    · rw [Sym2.eq_swap]; exact haux huv.symm h2

/-- `isEdgeOnPath` decides whether `edgeOfIdx h e he` belongs to `T.pathEdgeSet a b`. -/
theorem isEdgeOnPath_iff {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    (a b : Fin n) {e : ℕ} (he : e < 2 * n - 3) :
    isEdgeOnPath (2 * n - 2) mat (distTable (2 * n - 2) mat) a.1 b.1 e = true ↔
      edgeOfIdx h e he ∈ (phyloOfAdjMat n mat h).pathEdgeSet a b := by
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat h
  let D := distTable m mat
  let v : T.V := (⟨e + 1, by have := h.hn; omega⟩ : Fin m)
  have hv_ne : v ≠ T.leaf ⟨0, by have := h.hn; omega⟩ := by
    intro h0; have : e + 1 = 0 := congrArg Fin.val h0; omega
  let u : T.V := T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩) v
  have hu_eq : parentOf m mat D (e + 1) = u.1 := parentOf_eq_treeParent h hv_ne
  have huv : T.graph.Adj u v := T.isTree.adj_treeParent hv_ne
  dsimp only [isEdgeOnPath]
  rw [hu_eq]
  simp only [Bool.or_eq_true, beq_iff_eq]
  have hd_au : getD2Nat D a.1 u.1 m = T.graph.dist (T.leaf a) u := distTable_eq_dist h (T.leaf a) u
  have hd_vb : getD2Nat D (e + 1) b.1 m = T.graph.dist v (T.leaf b) :=
    distTable_eq_dist h v (T.leaf b)
  have hd_av : getD2Nat D a.1 (e + 1) m = T.graph.dist (T.leaf a) v :=
    distTable_eq_dist h (T.leaf a) v
  have hd_ub : getD2Nat D u.1 b.1 m = T.graph.dist u (T.leaf b) := distTable_eq_dist h u (T.leaf b)
  have hd_ab : getD2Nat D a.1 b.1 m = T.graph.dist (T.leaf a) (T.leaf b) :=
    distTable_eq_dist h (T.leaf a) (T.leaf b)
  rw [hd_au, hd_vb, hd_av, hd_ub, hd_ab, ← mem_uniquePath_edges_iff_dist T.isTree huv]
  rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
    IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, edgeOfIdx_eq]

/-- Edge-index mask of `ℒ({a, b, c, d})` in `T₀`. -/
@[expose] def quartetMask (m : ℕ) (mat₀ : List (List Bool)) (D₀ : List (List ℕ))
    (a b c d : ℕ) : List ℕ :=
  let t := quartetType m D₀ a b c d
  (List.range (m - 1)).filter fun e ↦
    if t == 0 then isEdgeOnPath m mat₀ D₀ a b e || isEdgeOnPath m mat₀ D₀ c d e
    else if t == 1 then isEdgeOnPath m mat₀ D₀ a c e || isEdgeOnPath m mat₀ D₀ b d e
    else isEdgeOnPath m mat₀ D₀ a d e || isEdgeOnPath m mat₀ D₀ b c e

/-- All strictly increasing 4-tuples `0 ≤ a < b < c < d < n`. -/
@[expose] def quadList (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range n).flatMap fun a ↦
    ((List.range n).filter (fun b ↦ decide (a < b))).flatMap fun b ↦
      ((List.range n).filter (fun c ↦ decide (b < c))).flatMap fun c ↦
        ((List.range n).filter (fun d ↦ decide (c < d))).map fun d ↦
          ((a, b), (c, d))

/-- List of edge-index masks of all incompatible quartets of `(n, mats)` relative to `mats[0]`. -/
@[expose] def incompatibleMasks (n : ℕ) (mats : List (List (List Bool))) : List (List ℕ) :=
  let m := 2 * n - 2
  let mat₀ := mats.headD []
  let D₀ := distTable m mat₀
  let Ds := mats.map (distTable m)
  ((quadList n).filter fun q ↦
    Ds.any fun D ↦
      quartetType m D q.1.1 q.1.2 q.2.1 q.2.2 !=
        quartetType m D₀ q.1.1 q.1.2 q.2.1 q.2.2).map fun q ↦
    quartetMask m mat₀ D₀ q.1.1 q.1.2 q.2.1 q.2.2

/-- Exact specification of `quartetMask` on a valid tree matrix. -/
theorem quartetMask_spec {n : ℕ} {mat₀ : List (List Bool)} (h : ValidAdjMat n mat₀)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let m := 2 * n - 2
    let Q := quartetMask m mat₀ (distTable m mat₀) a.1 b.1 c.1 d.1
    Q.Nodup ∧
      (∀ e ∈ Q, e < 2 * n - 3) ∧
      Q ≠ [] ∧
      ∀ (e : ℕ) (he : e < 2 * n - 3),
        e ∈ Q ↔ edgeOfIdx h e he ∈ (phyloOfAdjMat n mat₀ h).quartetEdges {a, b, c, d} := by
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat₀ h
  let D₀ := distTable m mat₀
  have hQ_nd : (quartetMask m mat₀ D₀ a.1 b.1 c.1 d.1).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hQ_lt : ∀ e ∈ quartetMask m mat₀ D₀ a.1 b.1 c.1 d.1, e < 2 * n - 3 := by
    intro e he
    have := List.mem_range.mp (List.mem_filter.mp he).1
    have := h.hn
    omega
  have hmem_iff : ∀ (e : ℕ) (he : e < 2 * n - 3),
      e ∈ quartetMask m mat₀ D₀ a.1 b.1 c.1 d.1 ↔
        edgeOfIdx h e he ∈ T.quartetEdges {a, b, c, d} := by
    intro e he
    have hspec := quartetType_spec h hab hac had hbc hbd hcd
    unfold quartetMask
    simp only [List.mem_filter, List.mem_range, show e < m - 1 by omega, true_and]
    rcases T.exists_quartetSplit hab hac had hbc hbd hcd with hsp | hsp | hsp
    · have ht0 : quartetType m D₀ a.1 b.1 c.1 d.1 = 0 := hspec.1.mpr hsp
      simp only [ht0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true]
      rw [isEdgeOnPath_iff h a b he, isEdgeOnPath_iff h c d he,
        T.quartetEdges_eq_of_hasQuartetSplit hsp, Set.mem_union]
    · have ht1 : quartetType m D₀ a.1 b.1 c.1 d.1 = 1 := hspec.2.1.mpr hsp
      simp only [ht1, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by decide,
        Bool.false_eq_true, Bool.or_eq_true]
      have hset : ({a, b, c, d} : Set (Fin n)) = {a, c, b, d} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      rw [isEdgeOnPath_iff h a c he, isEdgeOnPath_iff h b d he, hset,
        T.quartetEdges_eq_of_hasQuartetSplit hsp, Set.mem_union]
    · have ht2 : quartetType m D₀ a.1 b.1 c.1 d.1 = 2 := hspec.2.2.mpr hsp
      simp only [ht2, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
      have hset : ({a, b, c, d} : Set (Fin n)) = {a, d, b, c} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      rw [isEdgeOnPath_iff h a d he, isEdgeOnPath_iff h b c he, hset,
        T.quartetEdges_eq_of_hasQuartetSplit hsp, Set.mem_union]
  have hne : quartetMask m mat₀ D₀ a.1 b.1 c.1 d.1 ≠ [] := by
    have hex_edge : ∃ g ∈ T.quartetEdges {a, b, c, d}, g ∈ T.edges := by
      have hpair : ∀ x y : Fin n, x ≠ y → ∃ g ∈ T.pathEdgeSet x y, g ∈ T.edges := by
        intro x y hxy
        have hne_xy : T.leaf x ≠ T.leaf y := fun h1 ↦ hxy (T.leaf.injective h1)
        have hpos : 0 < (T.isTree.uniquePath (T.leaf x) (T.leaf y)).length := by
          rw [T.isTree.uniquePath_length_eq_dist]
          exact T.isTree.connected.pos_dist_of_ne hne_xy
        have hne_e : (T.isTree.uniquePath (T.leaf x) (T.leaf y)).edges ≠ [] := by
          intro hnil; have hlen := congrArg List.length hnil
          rw [Walk.length_edges, List.length_nil] at hlen; omega
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne_e
        refine ⟨g, ?_, (T.mem_edges_iff).mpr (Walk.edges_subset_edgeSet _ hg)⟩
        rw [BinaryPhyloTree.pathEdgeSet_eq_edgeSet, T.subtree_pair_eq_pathSubgraph,
          IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
        exact hg
      rcases T.exists_quartetSplit hab hac had hbc hbd hcd with hsp | hsp | hsp
      · obtain ⟨g, hg, hge⟩ := hpair a b hab
        exact ⟨g, by rw [T.quartetEdges_eq_of_hasQuartetSplit hsp]; exact Or.inl hg, hge⟩
      · obtain ⟨g, hg, hge⟩ := hpair a c hac
        have hset : ({a, b, c, d} : Set (Fin n)) = {a, c, b, d} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        exact ⟨g, by rw [hset, T.quartetEdges_eq_of_hasQuartetSplit hsp]; exact Or.inl hg, hge⟩
      · obtain ⟨g, hg, hge⟩ := hpair a d had
        have hset : ({a, b, c, d} : Set (Fin n)) = {a, d, b, c} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        exact ⟨g, by rw [hset, T.quartetEdges_eq_of_hasQuartetSplit hsp]; exact Or.inl hg, hge⟩
    obtain ⟨g, hgQ, hgE⟩ := hex_edge
    obtain ⟨e, he, rfl⟩ := exists_idx_of_mem_edges h hgE
    exact List.ne_nil_of_mem ((hmem_iff e he).mpr hgQ)
  exact ⟨hQ_nd, hQ_lt, hne, hmem_iff⟩

private lemma mem_quadList_iff {n : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)} :
    q ∈ quadList n ↔ q.1.1 < q.1.2 ∧ q.1.2 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 < n := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [quadList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hab⟩, c', ⟨hc', hbc⟩, d', ⟨hd', hcd⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    omega
  · rintro ⟨hab, hbc, hcd, hdn⟩
    exact ⟨a, by omega, b, ⟨by omega, hab⟩, c, ⟨by omega, hbc⟩, d, ⟨hdn, hcd⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩⟩

private lemma list_headD_eq_getElem_zero {α : Type} (l : List α) (hl : 0 < l.length) (d : α) :
    l.headD d = l[0]'hl := by
  cases l with
  | nil => simp at hl
  | cons a t => rfl

/-- Exact correspondence between `incompatibleMasks inp.1 inp.2` and `incompatibleQuartets T i₀`
for any valid MAF input `inp`. -/
theorem incompatibleMasks_spec (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp) :
    let n := inp.1
    let T := treeFamilyOfInput inp h
    let hpos : 0 < inp.2.length := List.length_pos_of_ne_nil h.ne_nil
    let i₀ : Fin inp.2.length := ⟨0, hpos⟩
    let h₀ : ValidAdjMat n (inp.2[0]'hpos) := h.valid _ (List.getElem_mem hpos)
    let sets := incompatibleMasks n inp.2
    (∀ Q ∈ sets, Q ≠ [] ∧ Q.Nodup ∧ ∀ e ∈ Q, e < 2 * n - 3) ∧
    (∀ Q ∈ sets, ∃ S ∈ incompatibleQuartets T i₀,
      ∀ (e : ℕ) (he : e < 2 * n - 3), e ∈ Q ↔ edgeOfIdx h₀ e he ∈ (T i₀).quartetEdges S) ∧
    (∀ S ∈ incompatibleQuartets T i₀, ∃ Q ∈ sets,
      ∀ (e : ℕ) (he : e < 2 * n - 3), e ∈ Q ↔ edgeOfIdx h₀ e he ∈ (T i₀).quartetEdges S) := by
  classical
  let n := inp.1
  let m := 2 * n - 2
  let hpos : 0 < inp.2.length := List.length_pos_of_ne_nil h.ne_nil
  have hhead : inp.2.headD [] = inp.2[0]'hpos := list_headD_eq_getElem_zero inp.2 hpos []
  let T := treeFamilyOfInput inp h
  let i₀ : Fin inp.2.length := ⟨0, hpos⟩
  let h₀ : ValidAdjMat n (inp.2[0]'hpos) := h.valid _ (List.getElem_mem hpos)
  have hincomp_iff_type : ∀ {a b c d : Fin n},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Set (Fin n)) ∈ incompatibleQuartets T i₀ ↔
        (inp.2.map (distTable m)).any (fun D ↦
          quartetType m D a.1 b.1 c.1 d.1 !=
            quartetType m (distTable m inp.2[0]) a.1 b.1 c.1 d.1) = true) := by
    intro a b c d hab hac had hbc hbd hcd
    rw [mem_incompatibleQuartets_iff, List.any_eq_true]
    have hcard4 : ({a, b, c, d} : Set (Fin n)).ncard = 4 :=
      ncard_eq_four_iff.mpr ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    constructor
    · rintro ⟨j, hinc⟩
      have hnot_iso := (isIncompatibleQuartet_iff.mp hinc).2
      have h_j : ValidAdjMat n inp.2[j.1] := h.valid _ (List.getElem_mem j.2)
      refine ⟨distTable m inp.2[j.1], List.mem_map.mpr ⟨inp.2[j.1], List.getElem_mem j.2, rfl⟩,
        ?_⟩
      rw [bne_iff_ne]
      intro heq
      apply hnot_iso
      rw [(T i₀).restrictIso_quartet_iff (T j) hab hac had hbc hbd hcd]
      have hs0 := quartetType_spec h₀ hab hac had hbc hbd hcd
      have hsj := quartetType_spec h_j hab hac had hbc hbd hcd
      dsimp only [T, i₀]
      rw [treeFamilyOfInput_eq, treeFamilyOfInput_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [← hs0.1, ← hsj.1, heq]
      · rw [← hs0.2.1, ← hsj.2.1, heq]
      · rw [← hs0.2.2, ← hsj.2.2, heq]
    · rintro ⟨D, hDmem, hne⟩
      obtain ⟨mat, hmat_mem, rfl⟩ := List.mem_map.mp hDmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmat_mem
      have h_j : ValidAdjMat n inp.2[j] := h.valid _ (List.getElem_mem hj)
      refine ⟨⟨j, hj⟩, isIncompatibleQuartet_iff.mpr ⟨hcard4, ?_⟩⟩
      intro hiso
      rw [(T i₀).restrictIso_quartet_iff (T ⟨j, hj⟩) hab hac had hbc hbd hcd] at hiso
      have hs0 := quartetType_spec h₀ hab hac had hbc hbd hcd
      have hsj := quartetType_spec h_j hab hac had hbc hbd hcd
      rw [bne_iff_ne] at hne
      dsimp only [T, i₀] at hiso
      rw [treeFamilyOfInput_eq, treeFamilyOfInput_eq] at hiso
      rcases (phyloOfAdjMat n inp.2[0] h₀).exists_quartetSplit hab hac had hbc hbd hcd with
        hsp | hsp | hsp
      · exact hne ((hsj.1.mpr (hiso.1.mp hsp)).trans (hs0.1.mpr hsp).symm)
      · exact hne ((hsj.2.1.mpr (hiso.2.1.mp hsp)).trans (hs0.2.1.mpr hsp).symm)
      · exact hne ((hsj.2.2.mpr (hiso.2.2.mp hsp)).trans (hs0.2.2.mpr hsp).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    unfold incompatibleMasks at hQ
    rw [hhead] at hQ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
    have hql := mem_quadList_iff.mp (List.mem_filter.mp hq).1
    let a : Fin n := ⟨q.1.1, by omega⟩
    let b : Fin n := ⟨q.1.2, by omega⟩
    let c : Fin n := ⟨q.2.1, by omega⟩
    let d : Fin n := ⟨q.2.2, by omega⟩
    have hsp := quartetMask_spec h₀ (a := a) (b := b) (c := c) (d := d)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [a, b] at this; omega)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [a, c] at this; omega)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [a, d] at this; omega)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [b, c] at this; omega)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [b, d] at this; omega)
      (by intro h1; have := congrArg Fin.val h1; dsimp only [c, d] at this; omega)
    exact ⟨hsp.2.2.1, hsp.1, hsp.2.1⟩
  · intro Q hQ
    unfold incompatibleMasks at hQ
    rw [hhead] at hQ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨hq_quad, hq_any⟩ := List.mem_filter.mp hq
    have hql := mem_quadList_iff.mp hq_quad
    let a : Fin n := ⟨q.1.1, by omega⟩
    let b : Fin n := ⟨q.1.2, by omega⟩
    let c : Fin n := ⟨q.2.1, by omega⟩
    let d : Fin n := ⟨q.2.2, by omega⟩
    have hab : a ≠ b := by intro h1; have := congrArg Fin.val h1; dsimp only [a, b] at this; omega
    have hac : a ≠ c := by intro h1; have := congrArg Fin.val h1; dsimp only [a, c] at this; omega
    have had : a ≠ d := by intro h1; have := congrArg Fin.val h1; dsimp only [a, d] at this; omega
    have hbc : b ≠ c := by intro h1; have := congrArg Fin.val h1; dsimp only [b, c] at this; omega
    have hbd : b ≠ d := by intro h1; have := congrArg Fin.val h1; dsimp only [b, d] at this; omega
    have hcd : c ≠ d := by intro h1; have := congrArg Fin.val h1; dsimp only [c, d] at this; omega
    refine ⟨{a, b, c, d}, (hincomp_iff_type hab hac had hbc hbd hcd).mpr hq_any, ?_⟩
    exact (quartetMask_spec h₀ hab hac had hbc hbd hcd).2.2.2
  · intro S hS
    obtain ⟨j, hinc⟩ := mem_incompatibleQuartets_iff.mp hS
    have hcard4 := (isIncompatibleQuartet_iff.mp hinc).1
    have hfin4 : S.toFinset.card = 4 := by
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    let emb : Fin 4 ↪o Fin n := S.toFinset.orderEmbOfFin hfin4
    let a := emb 0; let b := emb 1; let c := emb 2; let d := emb 3
    have hab_lt : a.1 < b.1 := emb.strictMono (by decide : (0 : Fin 4) < 1)
    have hbc_lt : b.1 < c.1 := emb.strictMono (by decide : (1 : Fin 4) < 2)
    have hcd_lt : c.1 < d.1 := emb.strictMono (by decide : (2 : Fin 4) < 3)
    have hS_eq : S = {a, b, c, d} := by
      ext x
      have hmem_iff : x ∈ S ↔ x ∈ Finset.image emb Finset.univ := by
        dsimp only [emb]
        rw [Finset.image_orderEmbOfFin_univ, Set.mem_toFinset]
      rw [hmem_iff]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩
        fin_cases r <;> simp [a, b, c, d]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hab : a ≠ b := by intro h1; have := congrArg Fin.val h1; omega
    have hac : a ≠ c := by intro h1; have := congrArg Fin.val h1; omega
    have had : a ≠ d := by intro h1; have := congrArg Fin.val h1; omega
    have hbc : b ≠ c := by intro h1; have := congrArg Fin.val h1; omega
    have hbd : b ≠ d := by intro h1; have := congrArg Fin.val h1; omega
    have hcd : c ≠ d := by intro h1; have := congrArg Fin.val h1; omega
    rw [hS_eq] at hS ⊢
    have hany := (hincomp_iff_type hab hac had hbc hbd hcd).mp hS
    refine ⟨quartetMask m inp.2[0] (distTable m inp.2[0]) a.1 b.1 c.1 d.1, ?_,
      (quartetMask_spec h₀ hab hac had hbc hbd hcd).2.2.2⟩
    unfold incompatibleMasks
    rw [hhead]
    exact List.mem_map.mpr ⟨((a.1, b.1), (c.1, d.1)),
      List.mem_filter.mpr ⟨mem_quadList_iff.mpr ⟨hab_lt, hbc_lt, hcd_lt, d.2⟩, hany⟩, rfl⟩

/-! ### 2. Edge Deletion and Leaf-Partition Extraction -/

/-- Adjacency matrix obtained from `mat₀` by deleting the edges indexed by `E`. -/
@[expose] def edgeDeletedMat (m : ℕ) (mat₀ : List (List Bool)) (D₀ : List (List ℕ))
    (E : List ℕ) : List (List Bool) :=
  (List.range m).map fun u ↦
    (List.range m).map fun v ↦
      getD2Bool mat₀ u v &&
        !(E.any fun e ↦
          let c := e + 1
          let p := parentOf m mat₀ D₀ c
          (u == c && v == p) || (u == p && v == c))

/-- Extract the leaf-partition components of `T₀ - E` as a list of nonempty deduplicated lists
of leaf indices in `{0, ..., n - 1}`. -/
@[expose] def extractPartitionAlgo (n : ℕ) (mat₀ : List (List Bool)) (E : List ℕ) :
    List (List ℕ) :=
  let m := 2 * n - 2
  let D₀ := distTable m mat₀
  let Ddel := distTable m (edgeDeletedMat m mat₀ D₀ E)
  let reps := (List.range n).filter fun x ↦
    !((List.range x).any fun y ↦ decide (getD2Nat Ddel y x m < m))
  reps.map fun x ↦
    (List.range n).filter fun y ↦ decide (getD2Nat Ddel x y m < m)

private lemma getD_bool_eq_getElem (l : List Bool) (i : ℕ) (hi : i < l.length) :
    l.getD i false = l[i] := by
  simp [List.getD, hi]

private lemma getD_list_eq_getElem' {α : Type} (l : List (List α)) (i : ℕ) (hi : i < l.length) :
    l.getD i [] = l[i] := by
  simp [List.getD, hi]

/-- Exact correspondence between `extractPartitionAlgo n mat₀ E` and
`(phyloOfAdjMat n mat₀ h).partitionOfEdges E_fin`. -/
theorem extractPartitionAlgo_spec {n : ℕ} {mat₀ : List (List Bool)} (h : ValidAdjMat n mat₀)
    (E : List ℕ) (hE_lt : ∀ e ∈ E, e < 2 * n - 3)
    (E_fin : Finset (Sym2 (phyloOfAdjMat n mat₀ h).V))
    (hE_eq : ∀ g, g ∈ E_fin ↔ ∃ e ∈ E, ∃ he : e < 2 * n - 3, edgeOfIdx h e he = g) :
    let T := phyloOfAdjMat n mat₀ h
    let out := extractPartitionAlgo n mat₀ E
    let F := T.partitionOfEdges E_fin
    (∀ C ∈ out, C ≠ [] ∧ C.Nodup ∧ ∀ x ∈ C, x < n) ∧
    out.Nodup ∧
    out.length = F.parts.card ∧
    (∀ C ∈ out, ({x : Fin n | x.1 ∈ C} : Set (Fin n)) ∈ F.parts) ∧
    (∀ Y ∈ F.parts, ∃ C ∈ out, ({x : Fin n | x.1 ∈ C} : Set (Fin n)) = Y) := by
  classical
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat₀ h
  let D₀ := distTable m mat₀
  let matDel := edgeDeletedMat m mat₀ D₀ E
  let Ddel := distTable m matDel
  have hmatDel_get : ∀ u v : Fin m,
      getD2Bool matDel u.1 v.1 =
        (getD2Bool mat₀ u.1 v.1 &&
          !(E.any fun e ↦
            let c := e + 1
            let p := parentOf m mat₀ D₀ c
            (u.1 == c && v.1 == p) || (u.1 == p && v.1 == c))) := by
    intro u v
    rw [getD2Bool_getElem (by simp [matDel, edgeDeletedMat, u.2])
      (by simp [matDel, edgeDeletedMat, v.2])]
    simp only [matDel, edgeDeletedMat, List.getElem_map, List.getElem_range]
  have hmatDel_symm : ∀ u v : Fin m, getD2Bool matDel u.1 v.1 = getD2Bool matDel v.1 u.1 := by
    intro u v
    rw [hmatDel_get u v, hmatDel_get v u, h.symm u v]
    congr 3
    funext e
    simp only [Bool.or_comm, Bool.and_comm]
  have hmatDel_loop : ∀ u : Fin m, getD2Bool matDel u.1 u.1 = false := by
    intro u
    rw [hmatDel_get u u, h.loopless u]
    rfl
  have hgraph_adj : ∀ u v : T.V,
      (adjGraph m matDel : SimpleGraph T.V).Adj u v ↔
        (T.graph.deleteEdges (E_fin : Set (Sym2 T.V))).Adj u v := by
    intro u v
    let u' : Fin m := u
    let v' : Fin m := v
    rw [SimpleGraph.deleteEdges_adj]
    have h1 : (adjGraph m matDel : SimpleGraph T.V).Adj u v ↔
        getD2Bool matDel u'.1 v'.1 = true := by
      constructor
      · rintro ⟨-, h1 | h2⟩
        · exact h1
        · rwa [hmatDel_symm u' v']
      · intro huv
        refine ⟨?_, Or.inl huv⟩
        rintro rfl
        rw [hmatDel_loop u'] at huv
        exact Bool.false_ne_true huv
    rw [h1, hmatDel_get u' v', Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ← h.adj_iff (u := u') (v := v')]
    constructor
    · rintro ⟨huv, hnot⟩
      refine ⟨huv, fun hmem ↦ hnot ?_⟩
      obtain ⟨e, heE, he_lt, he_eq⟩ := (hE_eq s(u, v)).mp (Finset.mem_coe.mp hmem)
      rw [List.any_eq_true]
      refine ⟨e, heE, ?_⟩
      have hv_ne : (⟨e + 1, by have := h.hn; omega⟩ : Fin m) ≠
          ⟨0, by have := h.hn; omega⟩ := by
        intro h0; have : e + 1 = 0 := congrArg Fin.val h0; omega
      have hp_eq : parentOf m mat₀ D₀ (e + 1) =
          (T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩)
            (⟨e + 1, by have := h.hn; omega⟩ : Fin m)).1 :=
        parentOf_eq_treeParent h hv_ne
      dsimp only
      rw [hp_eq]
      rw [edgeOfIdx_eq] at he_eq
      rcases Sym2.eq_iff.mp he_eq with ⟨hp, hc⟩ | ⟨hp, hc⟩
      · have hp' : u'.1 = (T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩)
            (⟨e + 1, by have := h.hn; omega⟩ : Fin m)).1 := congrArg Fin.val hp.symm
        have hc' : v'.1 = e + 1 := congrArg Fin.val hc.symm
        simp [hp', hc']
      · have hc' : u'.1 = e + 1 := congrArg Fin.val hc.symm
        have hp' : v'.1 = (T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩)
            (⟨e + 1, by have := h.hn; omega⟩ : Fin m)).1 := congrArg Fin.val hp.symm
        simp [hp', hc']
    · rintro ⟨huv, hnot⟩
      refine ⟨huv, fun hany ↦ hnot ?_⟩
      obtain ⟨e, heE, hpair⟩ := List.any_eq_true.mp hany
      have he_lt : e < 2 * n - 3 := hE_lt e heE
      have hv_ne : (⟨e + 1, by have := h.hn; omega⟩ : Fin m) ≠
          ⟨0, by have := h.hn; omega⟩ := by
        intro h0; have : e + 1 = 0 := congrArg Fin.val h0; omega
      have hp_eq : parentOf m mat₀ D₀ (e + 1) =
          (T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩)
            (⟨e + 1, by have := h.hn; omega⟩ : Fin m)).1 :=
        parentOf_eq_treeParent h hv_ne
      dsimp only at hpair
      rw [hp_eq] at hpair
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
      refine Finset.mem_coe.mpr ((hE_eq s(u, v)).mpr ⟨e, heE, he_lt, ?_⟩)
      rw [edgeOfIdx_eq]
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [Sym2.eq_swap]
        exact congrArg₂ Sym2.mk (Fin.ext hv.symm) (Fin.ext hu.symm)
      · exact congrArg₂ Sym2.mk (Fin.ext hu.symm) (Fin.ext hv.symm)
  have hgraph_eq : (adjGraph m matDel : SimpleGraph T.V) =
      T.graph.deleteEdges (E_fin : Set (Sym2 T.V)) :=
    SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext (hgraph_adj u v))
  have hreach_iff : ∀ a b : Fin n,
      getD2Nat Ddel a.1 b.1 m < m ↔ Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V)) := by
    intro a b
    have hspec : getD2Nat Ddel a.1 b.1 m < m ↔
        (adjGraph m matDel : SimpleGraph T.V).Reachable (T.leaf a) (T.leaf b) :=
      (distTable_spec hmatDel_symm hmatDel_loop (T.leaf a) (T.leaf b)).2.1
    rw [hgraph_eq] at hspec
    exact hspec.trans (T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E_fin a b).symm
  have hdisj_refl : ∀ a : Fin n, Disjoint (T.pathEdgeSet a a) (E_fin : Set (Sym2 T.V)) := fun a ↦
    (T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E_fin a a).mpr
      (SimpleGraph.Reachable.refl (T.leaf a))
  have hdisj_symm : ∀ {a b : Fin n},
      Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V)) →
      Disjoint (T.pathEdgeSet b a) (E_fin : Set (Sym2 T.V)) := fun hab ↦
    (T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E_fin _ _).mpr
      ((T.disjoint_pathEdgeSet_iff_reachable_deleteEdges E_fin _ _).mp hab).symm
  let F := T.partitionOfEdges E_fin
  have hpart_eq : ∀ a : Fin n,
      ({b : Fin n | Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V))} : Set (Fin n)) ∈
        F.parts ∧
      ∀ Y ∈ F.parts, a ∈ Y →
        Y = {b : Fin n | Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V))} := by
    intro a
    obtain ⟨Y, hYF, haY⟩ := finpartition_exists_mem F a
    have hYeq : Y = {b : Fin n | Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V))} := by
      ext b
      constructor
      · intro hbY
        exact (T.same_part_partitionOfEdges_iff E_fin a b).mp ⟨Y, hYF, haY, hbY⟩
      · intro hsame
        obtain ⟨Y', hY'F, haY', hbY'⟩ := (T.same_part_partitionOfEdges_iff E_fin a b).mpr hsame
        have heq : Y' = Y := by
          by_contra hne
          exact Set.disjoint_left.mp (F.supIndep.pairwiseDisjoint hY'F hYF hne) haY' haY
        exact heq ▸ hbY'
    refine ⟨hYeq ▸ hYF, fun Y' hY'F haY' ↦ ?_⟩
    have heq : Y' = Y := by
      by_contra hne
      exact Set.disjoint_left.mp (F.supIndep.pairwiseDisjoint hY'F hYF hne) haY' haY
    exact heq.trans hYeq
  let reps := (List.range n).filter fun x ↦
    !((List.range x).any fun y ↦ decide (getD2Nat Ddel y x m < m))
  let compOf : ℕ → List ℕ := fun x ↦
    (List.range n).filter fun y ↦ decide (getD2Nat Ddel x y m < m)
  have hcomp_set : ∀ x : Fin n,
      ({y : Fin n | y.1 ∈ compOf x.1} : Set (Fin n)) =
        {y : Fin n | Disjoint (T.pathEdgeSet x y) (E_fin : Set (Sym2 T.V))} := by
    intro x
    ext y
    change y.1 ∈ compOf x.1 ↔ Disjoint (T.pathEdgeSet x y) (E_fin : Set (Sym2 T.V))
    simp only [compOf, List.mem_filter, List.mem_range, y.2, true_and, decide_eq_true_eq]
    exact hreach_iff x y
  have hreps_nd : reps.Nodup := List.Nodup.filter _ List.nodup_range
  have hreps_inj : ∀ x₁ ∈ reps, ∀ x₂ ∈ reps, compOf x₁ = compOf x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_lt : x₁ < n := List.mem_range.mp (List.mem_filter.mp hx₁).1
    have hx₂_lt : x₂ < n := List.mem_range.mp (List.mem_filter.mp hx₂).1
    have hx₁_min := (List.mem_filter.mp hx₁).2
    have hx₂_min := (List.mem_filter.mp hx₂).2
    have hself : x₁ ∈ compOf x₁ := by
      simp only [compOf, List.mem_filter, List.mem_range, hx₁_lt, true_and, decide_eq_true_eq]
      exact (hreach_iff ⟨x₁, hx₁_lt⟩ ⟨x₁, hx₁_lt⟩).mpr (hdisj_refl _)
    have hx₁_in_x₂ : x₁ ∈ compOf x₂ := heq ▸ hself
    have hlt21 : getD2Nat Ddel x₂ x₁ m < m :=
      of_decide_eq_true (List.mem_filter.mp hx₁_in_x₂).2
    have hlt12 : getD2Nat Ddel x₁ x₂ m < m := by
      have hs := (hreach_iff ⟨x₂, hx₂_lt⟩ ⟨x₁, hx₁_lt⟩).mp hlt21
      exact (hreach_iff ⟨x₁, hx₁_lt⟩ ⟨x₂, hx₂_lt⟩).mpr (hdisj_symm hs)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · rw [Bool.not_eq_true', List.any_eq_false] at hx₂_min
      exact absurd (decide_eq_true hlt12) (hx₂_min x₁ (List.mem_range.mpr h12))
    · rw [Bool.not_eq_true', List.any_eq_false] at hx₁_min
      exact absurd (decide_eq_true hlt21) (hx₁_min x₂ (List.mem_range.mpr h21))
  have hmap_nd : (reps.map compOf).Nodup :=
    List.Nodup.map_on hreps_inj hreps_nd
  have hmem_parts : ∀ C ∈ reps.map compOf, ({x : Fin n | x.1 ∈ C} : Set (Fin n)) ∈ F.parts := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hC
    have hx_lt : x < n := List.mem_range.mp (List.mem_filter.mp hx).1
    rw [hcomp_set ⟨x, hx_lt⟩]
    exact (hpart_eq ⟨x, hx_lt⟩).1
  have hsurj : ∀ Y ∈ F.parts, ∃ C ∈ reps.map compOf,
      ({x : Fin n | x.1 ∈ C} : Set (Fin n)) = Y := by
    intro Y hYF
    have hYne : Y.Nonempty := finpartition_nonempty F hYF
    have hfin : (Y.toFinset.image Fin.val).Nonempty := by
      obtain ⟨a, ha⟩ := hYne
      exact ⟨a.1, Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr ha, rfl⟩⟩
    let xmin := (Y.toFinset.image Fin.val).min' hfin
    have hxmin_mem : xmin ∈ Y.toFinset.image Fin.val := Finset.min'_mem _ hfin
    obtain ⟨a, ha_fin, ha_val⟩ := Finset.mem_image.mp hxmin_mem
    have haY : a ∈ Y := Set.mem_toFinset.mp ha_fin
    have hYeq : Y = {b : Fin n | Disjoint (T.pathEdgeSet a b) (E_fin : Set (Sym2 T.V))} :=
      (hpart_eq a).2 Y hYF haY
    have ha_rep : a.1 ∈ reps := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr a.2, ?_⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro y hy hdec
      have hya : y < a.1 := List.mem_range.mp hy
      have hlt : getD2Nat Ddel y a.1 m < m := of_decide_eq_true hdec
      have hy_lt : y < n := hya.trans a.2
      have hsame : Disjoint (T.pathEdgeSet ⟨y, hy_lt⟩ a) (E_fin : Set (Sym2 T.V)) :=
        (hreach_iff ⟨y, hy_lt⟩ a).mp hlt
      have hyY : (⟨y, hy_lt⟩ : Fin n) ∈ Y := by
        rw [hYeq]; exact hdisj_symm hsame
      have hle : xmin ≤ y := Finset.min'_le _ y (Finset.mem_image.mpr
        ⟨(⟨y, hy_lt⟩ : Fin n), Set.mem_toFinset.mpr hyY, rfl⟩)
      omega
    exact ⟨compOf a.1, List.mem_map.mpr ⟨a.1, ha_rep, rfl⟩, (hcomp_set a).trans hYeq.symm⟩
  have hset_inj : ∀ C₁ ∈ reps.map compOf, ∀ C₂ ∈ reps.map compOf,
      ({x : Fin n | x.1 ∈ C₁} : Set (Fin n)) = {x : Fin n | x.1 ∈ C₂} → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq
    obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hC₁
    obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hC₂
    have h1 : ∀ y : ℕ, y ∈ compOf x₁ ↔ y ∈ compOf x₂ := by
      intro y
      by_cases hy : y < n
      · exact Set.ext_iff.mp heq ⟨y, hy⟩
      · simp [compOf, hy]
    apply List.filter_congr
    intro y hy
    have hy_lt := List.mem_range.mp hy
    have := h1 y
    simp only [compOf, List.mem_filter, List.mem_range, hy_lt, true_and, decide_eq_true_eq] at this
    exact decide_eq_decide.mpr this
  have hlen_eq : (reps.map compOf).length = F.parts.card := by
    rw [← List.toFinset_card_of_nodup hmap_nd]
    have himg : (reps.map compOf).toFinset.image (fun C ↦ ({x : Fin n | x.1 ∈ C} : Set (Fin n))) =
        F.parts := by
      ext Y
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨C, hC, rfl⟩; exact hmem_parts C hC
      · intro hY; exact hsurj Y hY
    rw [← himg, Finset.card_image_of_injOn]
    intro C₁ hC₁ C₂ hC₂ heq
    exact hset_inj C₁ (List.mem_toFinset.mp hC₁) C₂ (List.mem_toFinset.mp hC₂) heq
  refine ⟨?_, hmap_nd, hlen_eq, hmem_parts, hsurj⟩
  intro C hC
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hC
  have hx_lt : x < n := List.mem_range.mp (List.mem_filter.mp hx).1
  have hself : x ∈ compOf x := by
    simp only [compOf, List.mem_filter, List.mem_range, hx_lt, true_and, decide_eq_true_eq]
    exact (hreach_iff ⟨x, hx_lt⟩ ⟨x, hx_lt⟩).mpr (hdisj_refl _)
  refine ⟨List.ne_nil_of_mem hself, List.Nodup.filter _ List.nodup_range, fun y hy ↦ ?_⟩
  exact List.mem_range.mp (List.mem_filter.mp hy).1

/-! ### 3. Polynomial-Time Certificates -/

private lemma cpt_congr {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e₁ e₂) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g e₁ e₂ := by
  have heq : f = g := funext h
  exact heq ▸ hf

private theorem computableInPolyTime_parentOf :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × ℕ ↦
        parentOf p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encAdjMat) (encList (encList encUnary))) encUnary)
      encUnary := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair (encPair encUnary encAdjMat) encD) encUnary
  let encQ := encPair encIn encUnary
  have hm : ComputableInPolyTime (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × ℕ ↦ p.1.1.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have htest : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦
        getD2Bool q.1.1.1.2 q.2 q.1.2 &&
          (getD2Nat q.1.1.2 0 q.2 q.1.1.1.1 + 1 == getD2Nat q.1.1.2 0 q.1.2 q.1.1.1.1))
      encQ encBool := by
    have hm' : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ q.1.1.1.1) encQ encUnary :=
      cpt_congr (hm.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hmat' : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ q.1.1.1.2) encQ encAdjMat :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    have hD' : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ q.1.1.2) encQ encD :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hv' : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hu' : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hadj := cpt_congr (computableInPolyTime_getD2Bool.comp (hmat'.prod (hu'.prod hv')))
      (fun _ ↦ rfl)
    have hd0u := cpt_congr (computableInPolyTime_getD2Nat.comp
      ((hD'.prod ((ComputableInPolyTime.const 0).prod hu')).prod hm')) (fun _ ↦ rfl)
    have hd0v := cpt_congr (computableInPolyTime_getD2Nat.comp
      ((hD'.prod ((ComputableInPolyTime.const 0).prod hv')).prod hm')) (fun _ ↦ rfl)
    have heq := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_add' hd0u (ComputableInPolyTime.const 1)) hd0v
    exact ComputableInPolyTime.bool_and' hadj heq
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun x u ↦ getD2Bool x.1.1.2 u x.2 &&
      (getD2Nat x.1.2 0 u x.1.1.1 + 1 == getD2Nat x.1.2 0 x.2 x.1.1.1))
    (ComputableInPolyTime.unary_range' hm) htest
  exact cpt_congr ((ComputableInPolyTime.headD (encA := encUnary)
    (encL := encList encUnary) 0).comp hfilt) (fun _ ↦ rfl)

private theorem computableInPolyTime_quartetType :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        quartetType p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      encUnary := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair encUnary encD)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hm : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.1.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hD : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.1.2) encIn encD :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have ha : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.2.1.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))) (fun _ ↦ rfl)
  have hb : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.2.1.2) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))) (fun _ ↦ rfl)
  have hc : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.2.2.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))) (fun _ ↦ rfl)
  have hd : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.2.2.2) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))) (fun _ ↦ rfl)
  have dab := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (ha.prod hb)).prod hm))
    (fun _ ↦ rfl)
  have dcd := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hc.prod hd)).prod hm))
    (fun _ ↦ rfl)
  have dac := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (ha.prod hc)).prod hm))
    (fun _ ↦ rfl)
  have dbd := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hb.prod hd)).prod hm))
    (fun _ ↦ rfl)
  have hs1 := ComputableInPolyTime.unary_add' dab dcd
  have hs2 := ComputableInPolyTime.unary_add' dac dbd
  have hc1 := ComputableInPolyTime.unary_lt' hs1 hs2
  have hc2 := ComputableInPolyTime.unary_lt' hs2 hs1
  have hinner : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        if decide (getD2Nat p.1.2 p.2.1.1 p.2.2.1 p.1.1 + getD2Nat p.1.2 p.2.1.2 p.2.2.2 p.1.1 <
            getD2Nat p.1.2 p.2.1.1 p.2.1.2 p.1.1 + getD2Nat p.1.2 p.2.2.1 p.2.2.2 p.1.1) = true
          then 1 else 2)
      encIn encUnary :=
    ComputableInPolyTime.ite' hc2
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 2)
  refine cpt_congr (ComputableInPolyTime.ite' hc1
    (ComputableInPolyTime.const (encOut := encUnary) 0) hinner) (fun p ↦ ?_)
  simp [quartetType]

private theorem computableInPolyTime_isEdgeOnPath :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦
        isEdgeOnPath p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encAdjMat) (encList (encList encUnary)))
        (encPair encUnary encUnary)) encUnary)
      encBool := by
  let encD := encList (encList encUnary)
  let encT := encPair (encPair encUnary encAdjMat) encD
  let encIn := encPair (encPair encT (encPair encUnary encUnary)) encUnary
  have hT : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encT :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hm : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.1.1.1.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hT))
      (fun _ ↦ rfl)
  have hD : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.1.1.2) encIn encD :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp hT) (fun _ ↦ rfl)
  have ha : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.1.2.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hb : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.1.2.2)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have he : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hv := ComputableInPolyTime.unary_add' he (ComputableInPolyTime.const 1)
  have hu := cpt_congr (computableInPolyTime_parentOf.comp (hT.prod hv)) (fun _ ↦ rfl)
  have dau := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (ha.prod hu)).prod hm))
    (fun _ ↦ rfl)
  have dvb := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hv.prod hb)).prod hm))
    (fun _ ↦ rfl)
  have dav := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (ha.prod hv)).prod hm))
    (fun _ ↦ rfl)
  have dub := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hu.prod hb)).prod hm))
    (fun _ ↦ rfl)
  have dab := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (ha.prod hb)).prod hm))
    (fun _ ↦ rfl)
  have h1 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' dau (ComputableInPolyTime.const 1)) dvb) dab
  have h2 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' dav (ComputableInPolyTime.const 1)) dub) dab
  exact cpt_congr (ComputableInPolyTime.bool_or' h1 h2) (fun _ ↦ rfl)

private theorem computableInPolyTime_quartetMask :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        quartetMask p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encUnary encAdjMat) (encList (encList encUnary)))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      (encList encUnary) := by
  let encD := encList (encList encUnary)
  let encT := encPair (encPair encUnary encAdjMat) encD
  let encQ4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encIn := encPair encT encQ4
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ p.1.1.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hlist := ComputableInPolyTime.unary_range'
    (ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1))
  have htest : ComputableInPolyTime
      (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
        let t := quartetType r.1.1.1.1 r.1.1.2 r.1.2.1.1 r.1.2.1.2 r.1.2.2.1 r.1.2.2.2
        if t == 0 then
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1.1 r.1.2.1.2 r.2 ||
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.2.1 r.1.2.2.2 r.2
        else if t == 1 then
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1.1 r.1.2.2.1 r.2 ||
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1.2 r.1.2.2.2 r.2
        else
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1.1 r.1.2.2.2 r.2 ||
          isEdgeOnPath r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1.2 r.1.2.2.1 r.2)
      (encPair encIn encUnary) encBool := by
    let encR := encPair encIn encUnary
    have hT : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦ r.1.1)
        encR encT :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hm' : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.1.1.1) encR encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hT))
        (fun _ ↦ rfl)
    have hD' : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.1.2) encR encD :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp hT) (fun _ ↦ rfl)
    have hQ : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.2) encR encQ4 :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have ha : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.2.1.1) encR encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ))
        (fun _ ↦ rfl)
    have hb : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.2.1.2) encR encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hQ))
        (fun _ ↦ rfl)
    have hc : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.2.2.1) encR encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hQ))
        (fun _ ↦ rfl)
    have hd : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦
          r.1.2.2.2) encR encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hQ))
        (fun _ ↦ rfl)
    have he : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ ↦ r.2)
        encR encUnary :=
      ComputableInPolyTime.snd _ _
    have ht := cpt_congr (computableInPolyTime_quartetType.comp ((hm'.prod hD').prod hQ))
      (fun _ ↦ rfl)
    have hp := fun {fx fy : (((ℕ × List (List Bool)) × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ →
        ℕ} (hx : ComputableInPolyTime fx encR encUnary)
        (hy : ComputableInPolyTime fy encR encUnary) ↦
      cpt_congr (computableInPolyTime_isEdgeOnPath.comp ((hT.prod (hx.prod hy)).prod he))
        (fun _ ↦ rfl)
    have hb0 := ComputableInPolyTime.bool_or' (hp ha hb) (hp hc hd)
    have hb1 := ComputableInPolyTime.bool_or' (hp ha hc) (hp hb hd)
    have hb2 := ComputableInPolyTime.bool_or' (hp ha hd) (hp hb hc)
    have hc0 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)
    have hc1 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite' hc0 hb0 (ComputableInPolyTime.ite' hc1 hb1 hb2)
  exact cpt_congr (ComputableInPolyTime.filterWithInput hlist htest) (fun _ ↦ rfl)

private theorem computableInPolyTime_quadList :
    ComputableInPolyTime quadList encUnary
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  let encQ4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        ((List.range p.1.1.1).filter (fun d ↦ decide (p.2 < d))).map fun d ↦
          ((p.1.1.2, p.1.2), (p.2, d)))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encQ4) := by
    let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
    let encQ := encPair encIn encUnary
    have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1) encIn encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.2) encIn encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt_D : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        encQ encBool :=
      ComputableInPolyTime.unary_lt'
        (cpt_congr (hc.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl) :
          ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encUnary)
        (ComputableInPolyTime.snd _ _)
    have hfilt := ComputableInPolyTime.filterWithInput (test := fun x d ↦ decide (x.2 < d))
      (ComputableInPolyTime.unary_range' hn) hlt_D
    have ha' : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    have hb' : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hc' : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hd' : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hbody : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1.2, q.1.1.2), (q.1.2, q.2)))
        encQ encQ4 := (ha'.prod hb').prod (hc'.prod hd')
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hfilt
  have hC : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦
        ((List.range p.1.1).filter (fun c ↦ decide (p.2 < c))).flatMap fun c ↦
          ((List.range p.1.1).filter (fun d ↦ decide (c < d))).map fun d ↦
            ((p.1.2, p.2), (c, d)))
      (encPair (encPair encUnary encUnary) encUnary) (encList encQ4) := by
    let encIn := encPair (encPair encUnary encUnary) encUnary
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) encIn encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2) encIn encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt_C : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.unary_lt'
        (cpt_congr (hb.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl) :
          ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
            (encPair encIn encUnary) encUnary)
        (ComputableInPolyTime.snd _ _)
    have hfilt := ComputableInPolyTime.filterWithInput (test := fun x c ↦ decide (x.2 < c))
      (ComputableInPolyTime.unary_range' hn) hlt_C
    exact ComputableInPolyTime.flatMapWith hD ComputableInPolyTime.id' hfilt
  have hB : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        ((List.range p.1).filter (fun b ↦ decide (p.2 < b))).flatMap fun b ↦
          ((List.range p.1).filter (fun c ↦ decide (b < c))).flatMap fun c ↦
            ((List.range p.1).filter (fun d ↦ decide (c < d))).map fun d ↦
              ((p.2, b), (c, d)))
      (encPair encUnary encUnary) (encList encQ4) := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have ha := ComputableInPolyTime.snd encUnary encUnary
    have hlt_B : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair encUnary encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt'
        (cpt_congr (ha.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl) :
          ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (ComputableInPolyTime.snd _ _)
    have hfilt := ComputableInPolyTime.filterWithInput (test := fun x b ↦ decide (x.2 < b))
      (ComputableInPolyTime.unary_range' hn) hlt_B
    exact ComputableInPolyTime.flatMapWith hC ComputableInPolyTime.id' hfilt
  exact cpt_congr (ComputableInPolyTime.flatMapWith hB ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.id')) (fun _ ↦ rfl)

/-- `incompatibleMasks` is computable in polynomial time. -/
theorem computableInPolyTime_incompatibleMasks :
    ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ incompatibleMasks inp.1 inp.2)
      encMAFInput (encList (encList encUnary)) := by
  let encQ4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encD := encList (encList encUnary)
  have hn : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.1)
      encMAFInput encUnary := ComputableInPolyTime.fst _ _
  have hmats : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.2)
      encMAFInput (encList encAdjMat) := ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ 2 * inp.1 - 2)
      encMAFInput encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 2)
  have hmat₀ : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.2.headD [])
      encMAFInput encAdjMat :=
    cpt_congr ((ComputableInPolyTime.headD (encA := encAdjMat)
      (encL := encList encAdjMat) []).comp hmats) (fun _ ↦ rfl)
  have hD₀ : ComputableInPolyTime
      (fun inp : ℕ × List (List (List Bool)) ↦ distTable (2 * inp.1 - 2) (inp.2.headD []))
      encMAFInput encD :=
    cpt_congr (computableInPolyTime_distTable.comp (hm.prod hmat₀)) (fun _ ↦ rfl)
  have hDs : ComputableInPolyTime
      (fun inp : ℕ × List (List (List Bool)) ↦ inp.2.map (distTable (2 * inp.1 - 2)))
      encMAFInput (encList encD) :=
    ComputableInPolyTime.mapWith computableInPolyTime_distTable hm hmats
  have hquads : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ quadList inp.1)
      encMAFInput (encList encQ4) :=
    cpt_congr (computableInPolyTime_quadList.comp hn) (fun _ ↦ rfl)
  let encP := encPair (encPair encUnary encD) (encList encD)
  have hpar := (hm.prod hD₀).prod hDs
  have htest_disagree : ComputableInPolyTime
      (fun r : ((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        r.1.2.any fun D ↦
          quartetType r.1.1.1 D r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 !=
            quartetType r.1.1.1 r.1.1.2 r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2)
      (encPair encP encQ4) encBool := by
    let encR := encPair encP encQ4
    let encS := encPair encR encD
    have hDs' : ComputableInPolyTime
        (fun r : ((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ r.1.2)
        encR (encList encD) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    refine ComputableInPolyTime.anyWithInput hDs' ?_
    have hm' : ComputableInPolyTime
        (fun s : (((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List (List ℕ) ↦ s.1.1.1.1) encS encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    have hD₀' : ComputableInPolyTime
        (fun s : (((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List (List ℕ) ↦ s.1.1.1.2) encS encD :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    have hQ' : ComputableInPolyTime
        (fun s : (((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List (List ℕ) ↦ s.1.2) encS encQ4 :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hD' : ComputableInPolyTime
        (fun s : (((ℕ × List (List ℕ)) × List (List (List ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List (List ℕ) ↦ s.2) encS encD :=
      ComputableInPolyTime.snd _ _
    have ht1 := cpt_congr (computableInPolyTime_quartetType.comp ((hm'.prod hD').prod hQ'))
      (fun _ ↦ rfl)
    have ht0 := cpt_congr (computableInPolyTime_quartetType.comp ((hm'.prod hD₀').prod hQ'))
      (fun _ ↦ rfl)
    exact cpt_congr (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq ht1 ht0)) (fun _ ↦ by simp [bne])
  have hfilt := ComputableInPolyTime.filterWith htest_disagree hpar hquads
  have hpar2 := (hm.prod hmat₀).prod hD₀
  exact cpt_congr (ComputableInPolyTime.mapWith computableInPolyTime_quartetMask hpar2 hfilt)
    (fun _ ↦ rfl)

private theorem computableInPolyTime_edgeDeletedMat :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ ↦
        edgeDeletedMat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encAdjMat) (encList (encList encUnary)))
        (encList encUnary))
      encAdjMat := by
  let encD := encList (encList encUnary)
  let encT := encPair (encPair encUnary encAdjMat) encD
  let encIn := encPair encT (encList encUnary)
  have hentry : ComputableInPolyTime
      (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦
        getD2Bool q.1.1.1.1.2 q.1.2 q.2 &&
          !(q.1.1.2.any fun e ↦
            let c := e + 1
            let p := parentOf q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 c
            (q.1.2 == c && q.2 == p) || (q.1.2 == p && q.2 == c)))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hT : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
        encQ encT :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hmat : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.2)
        encQ encAdjMat :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hT))
        (fun _ ↦ rfl)
    have hE : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        encQ (encList encUnary) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hu : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.2)
        encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hv : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.2)
        encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hadj := cpt_congr (computableInPolyTime_getD2Bool.comp (hmat.prod (hu.prod hv)))
      (fun _ ↦ rfl)
    have hany : ComputableInPolyTime
        (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦
          q.1.1.2.any fun e ↦
            let c := e + 1
            let p := parentOf q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 c
            (q.1.2 == c && q.2 == p) || (q.1.2 == p && q.2 == c))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hE ?_
      let encS := encPair encQ encUnary
      have hT' : ComputableInPolyTime
          (fun s : (((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦
            s.1.1.1.1) encS encT :=
        cpt_congr (hT.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have hu' : ComputableInPolyTime
          (fun s : (((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2)
          encS encUnary :=
        cpt_congr (hu.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have hv' : ComputableInPolyTime
          (fun s : (((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2)
          encS encUnary :=
        cpt_congr (hv.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have he' : ComputableInPolyTime
          (fun s : (((((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.2)
          encS encUnary :=
        ComputableInPolyTime.snd _ _
      have hc' := ComputableInPolyTime.unary_add' he' (ComputableInPolyTime.const 1)
      have hp' := cpt_congr (computableInPolyTime_parentOf.comp (hT'.prod hc')) (fun _ ↦ rfl)
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq hu' hc') (ComputableInPolyTime.unary_beq hv' hp'))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq hu' hp') (ComputableInPolyTime.unary_beq hv' hc'))
    exact ComputableInPolyTime.bool_and' hadj
      (cpt_congr (ComputableInPolyTime.bool_not.comp hany) (fun _ ↦ rfl))
  have hrow : ComputableInPolyTime
      (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ ↦
        (List.range r.1.1.1.1).map fun v ↦
          getD2Bool r.1.1.1.2 r.2 v &&
            !(r.1.2.any fun e ↦
              let c := e + 1
              let p := parentOf r.1.1.1.1 r.1.1.1.2 r.1.1.2 c
              (r.2 == c && v == p) || (r.2 == p && v == c)))
      (encPair encIn encUnary) (encList encBool) := by
    have hm : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ) × ℕ ↦ r.1.1.1.1)
        (encPair encIn encUnary) encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    exact ComputableInPolyTime.mapWith hentry ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range' hm)
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List (List ℕ)) × List ℕ ↦ p.1.1.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  exact cpt_congr (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' hm)) (fun _ ↦ rfl)

/-- `extractPartitionAlgo` is computable in polynomial time. -/
theorem computableInPolyTime_extractPartitionAlgo :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦ extractPartitionAlgo p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encAdjMat) (encList encUnary))
      encMAFOutput := by
  let encIn := encPair (encPair encUnary encAdjMat) (encList encUnary)
  let encD := encList (encList encUnary)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ p.1.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hmat₀ : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ p.1.2)
      encIn encAdjMat :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hE : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ p.2)
      encIn (encList encUnary) :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List ℕ ↦ 2 * p.1.1 - 2)
      encIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
      (ComputableInPolyTime.const 2)
  have hD₀ : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦ distTable (2 * p.1.1 - 2) p.1.2)
      encIn encD :=
    cpt_congr (computableInPolyTime_distTable.comp (hm.prod hmat₀)) (fun _ ↦ rfl)
  have hmatDel : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦
        edgeDeletedMat (2 * p.1.1 - 2) p.1.2 (distTable (2 * p.1.1 - 2) p.1.2) p.2)
      encIn encAdjMat :=
    cpt_congr
      (computableInPolyTime_edgeDeletedMat.comp (((hm.prod hmat₀).prod hD₀).prod hE))
      (fun _ ↦ rfl)
  have hDdel : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦
        distTable (2 * p.1.1 - 2)
          (edgeDeletedMat (2 * p.1.1 - 2) p.1.2 (distTable (2 * p.1.1 - 2) p.1.2) p.2))
      encIn encD :=
    cpt_congr (computableInPolyTime_distTable.comp (hm.prod hmatDel)) (fun _ ↦ rfl)
  have hreps : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ ↦
        (List.range p.1.1).filter fun x ↦
          !((List.range x).any fun y ↦
            decide (getD2Nat (distTable (2 * p.1.1 - 2)
              (edgeDeletedMat (2 * p.1.1 - 2) p.1.2
                (distTable (2 * p.1.1 - 2) p.1.2) p.2)) y x (2 * p.1.1 - 2) <
              2 * p.1.1 - 2)))
      encIn (encList encUnary) := by
    let encPar := encPair encUnary encD
    have htest : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ)) × ℕ ↦
          !((List.range q.2).any fun y ↦ decide (getD2Nat q.1.2 y q.2 q.1.1 < q.1.1)))
        (encPair encPar encUnary) encBool := by
      have hrange := ComputableInPolyTime.unary_range' (ComputableInPolyTime.snd encPar encUnary)
      have hany : ComputableInPolyTime
          (fun q : (ℕ × List (List ℕ)) × ℕ ↦
            (List.range q.2).any fun y ↦ decide (getD2Nat q.1.2 y q.2 q.1.1 < q.1.1))
          (encPair encPar encUnary) encBool := by
        let encS := encPair (encPair encPar encUnary) encUnary
        refine ComputableInPolyTime.anyWithInput hrange ?_
        have hm' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.1)
            encS encUnary :=
          cpt_congr ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
        have hD' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.2)
            encS encD :=
          cpt_congr ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
        have hx' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.2)
            encS encUnary :=
          cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (fun _ ↦ rfl)
        have hy' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.2)
            encS encUnary :=
          ComputableInPolyTime.snd _ _
        have hd := cpt_congr
          (computableInPolyTime_getD2Nat.comp ((hD'.prod (hy'.prod hx')).prod hm')) (fun _ ↦ rfl)
        exact ComputableInPolyTime.unary_lt' hd hm'
      exact cpt_congr (ComputableInPolyTime.bool_not.comp hany) (fun _ ↦ rfl)
    exact cpt_congr (ComputableInPolyTime.filterWith htest (hm.prod hDdel)
      (ComputableInPolyTime.unary_range' hn)) (fun _ ↦ rfl)
  have hcomp : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
        (List.range q.1.1.1).filter fun y ↦ decide (getD2Nat q.1.2 q.2 y q.1.1.2 < q.1.1.2))
      (encPair (encPair (encPair encUnary encUnary) encD) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair (encPair encUnary encUnary) encD) encUnary
    let encS := encPair encQ encUnary
    have hn' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.1.1)
        encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hn') ?_
    have hm' : ComputableInPolyTime (fun s : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.1.2)
        encS encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
    have hD' : ComputableInPolyTime (fun s : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.2)
        encS encD :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hx' : ComputableInPolyTime (fun s : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ s.1.2)
        encS encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hy' : ComputableInPolyTime (fun s : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ s.2)
        encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hd := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD'.prod (hx'.prod hy')).prod hm'))
      (fun _ ↦ rfl)
    exact ComputableInPolyTime.unary_lt' hd hm'
  exact cpt_congr (ComputableInPolyTime.mapWith hcomp ((hn.prod hm).prod hDdel) hreps)
    (fun _ ↦ rfl)

end

end Papers.arxiv_2409_08440
