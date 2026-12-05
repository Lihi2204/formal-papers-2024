module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.SegTree
public import Papers.arxiv_2406_03632.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM input encoding, workspace layout, and pure tree Euler tour

This module defines the Word-RAM input representation for rooted clique-trees with at most `Δ`
leaves per subtree (`BoundedLeafInstance`) and its `Δ = 1` specialization for RDV graphs
(`RDVInstance`), proves that every finite `BoundedLeafCliqueTreeRep` and `RDVRep` admits such a
CSR encoding, defines the flat linear-size Word-RAM workspace layout (`rdvWorkspace`), and
develops the pure recursive compressed Euler tour (`eulerTourRec`) matching our iterative Word-RAM
DFS.

## Main definitions

- `Papers.arxiv_2406_03632.BoundedLeafInstance`: CSR-serialized rooted clique-tree instance with
  at most `Δ` leaves per vertex subtree.
- `Papers.arxiv_2406_03632.RDVInstance`: `Δ = 1` specialization for RDV representations.
- `Papers.arxiv_2406_03632.encodeBoundedLeafInput`: flat `List ℕ` word encoding of an instance.
- `Papers.arxiv_2406_03632.rdvWorkspace`, `Papers.arxiv_2406_03632.outCountAddr`,
  `Papers.arxiv_2406_03632.outPairsBase`: linear workspace frontier and output addresses.
- `Papers.arxiv_2406_03632.BoundedLeafInstance.eulerTour`: pure compressed Euler tour induced
  by the CSR child order.

## Main results

- `Papers.arxiv_2406_03632.exists_boundedLeafInstance_of_rep`,
  `Papers.arxiv_2406_03632.exists_rdvInstance_of_rep`: every finite `BoundedLeafCliqueTreeRep`
  and `RDVRep` admits a valid CSR Word-RAM instance.
- `Papers.arxiv_2406_03632.length_encodeBoundedLeafInput`,
  `Papers.arxiv_2406_03632.inputFits_encodeBoundedLeafInput`: length and word-fit bounds.
- `Papers.arxiv_2406_03632.BoundedLeafInstance.toCompressedEulerTour`: certifies that the pure
  CSR DFS timestamps satisfy all axioms of `CompressedEulerTour`.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## CSR input instances for bounded-leaf clique-trees and RDV graphs -/

/-- A finite graph `G` on `Fin n` together with a `BoundedLeafCliqueTreeRep` on a rooted host tree
`(T, root)` of size `m ≥ 1`, equipped with CSR child lists of `(T, root)` and CSR leaf-endpoint
lists of `rep.leaves` of total length `L ≤ Δ * n`. -/
structure BoundedLeafInstance where
  /-- Number of nodes `|T| ≥ 1` in the host tree. -/
  m : ℕ
  hm : 1 ≤ m
  /-- The host tree `T` on `Fin m`. -/
  T : SimpleGraph (Fin m)
  /-- Chosen root of `T`. -/
  root : Fin m
  /-- Number of vertices `n = |V(G)|`. -/
  n : ℕ
  /-- The represented graph `G` on `Fin n`. -/
  G : SimpleGraph (Fin n)
  /-- Upper bound `Δ` on the number of leaves per vertex subtree. -/
  Δ : ℕ
  /-- Underlying `BoundedLeafCliqueTreeRep`. -/
  rep : BoundedLeafCliqueTreeRep G T root Δ
  /-- CSR offsets of child lists in `(T, root)` (`childStart 0 = 0`, `childStart m = m - 1`). -/
  childStart : Fin (m + 1) → ℕ
  childStart_zero : childStart ⟨0, Nat.succ_pos m⟩ = 0
  childStart_mono : Monotone childStart
  childStart_last : childStart ⟨m, Nat.lt_succ_self m⟩ = m - 1
  /-- Concatenated CSR child array of length `m - 1`. -/
  childList : Fin (m - 1) → Fin m
  /-- For every node `u`, its CSR child slice is duplicate-free. -/
  childList_nodup : ∀ u : Fin m,
    ∀ i j : Fin (m - 1),
      childStart ⟨u.1, by omega⟩ ≤ i.1 → i.1 < childStart ⟨u.1 + 1, by omega⟩ →
      childStart ⟨u.1, by omega⟩ ≤ j.1 → j.1 < childStart ⟨u.1 + 1, by omega⟩ →
      childList i = childList j → i = j
  /-- Exact child correspondence: `c` appears in `u`'s CSR slice iff `c` is a child of `u`. -/
  mem_childSlice_iff : ∀ u c : Fin m,
    rep.isTree.IsChild root u c ↔
      ∃ i : Fin (m - 1), childStart ⟨u.1, by omega⟩ ≤ i.1 ∧
        i.1 < childStart ⟨u.1 + 1, by omega⟩ ∧ childList i = c
  /-- Total number of stored leaf endpoints `L = ∑_v |leaves(v)| ≤ Δ * n`. -/
  L : ℕ
  hL_le : L ≤ Δ * n
  /-- CSR offsets of vertex leaf lists (`leafStart 0 = 0`, `leafStart n = L`). -/
  leafStart : Fin (n + 1) → ℕ
  leafStart_zero : leafStart ⟨0, Nat.succ_pos n⟩ = 0
  leafStart_mono : Monotone leafStart
  leafStart_last : leafStart ⟨n, Nat.lt_succ_self n⟩ = L
  /-- Concatenated CSR leaf-endpoint array of length `L`. -/
  leafList : Fin L → Fin m
  /-- Exact leaf-endpoint correspondence for every vertex `v`. -/
  mem_leafSlice_iff : ∀ (v : Fin n) (b : Fin m),
    b ∈ rep.leaves v ↔
      ∃ i : Fin L, leafStart ⟨v.1, by omega⟩ ≤ i.1 ∧
        i.1 < leafStart ⟨v.1 + 1, by omega⟩ ∧ leafList i = b

namespace BoundedLeafInstance

/-- The list of children of node `u` in the exact CSR order. -/
@[expose] def childrenList (inst : BoundedLeafInstance) (u : Fin inst.m) : List (Fin inst.m) :=
  let lo := inst.childStart ⟨u.1, by omega⟩
  let hi := inst.childStart ⟨u.1 + 1, by omega⟩
  (List.range (hi - lo)).pmap (fun k hk ↦
    inst.childList ⟨lo + k, by
      have hhi : hi ≤ inst.m - 1 :=
        inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
      have hk' := List.mem_range.mp hk
      omega⟩) (fun _ hk ↦ hk)

theorem mem_childrenList_iff (inst : BoundedLeafInstance) (u c : Fin inst.m) :
    c ∈ inst.childrenList u ↔ inst.rep.isTree.IsChild inst.root u c := by
  rw [inst.mem_childSlice_iff]
  unfold childrenList
  simp only [List.mem_pmap, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hhi : inst.childStart ⟨u.1 + 1, by omega⟩ ≤ inst.m - 1 :=
      inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
    exact ⟨⟨inst.childStart ⟨u.1, by omega⟩ + k, by omega⟩,
      by dsimp only; omega, by dsimp only; omega, rfl⟩
  · rintro ⟨i, hlo, hhi, rfl⟩
    refine ⟨i.1 - inst.childStart ⟨u.1, by omega⟩, by omega, ?_⟩
    congr 1; apply Fin.ext; dsimp only; omega

theorem childrenList_nodup (inst : BoundedLeafInstance) (u : Fin inst.m) :
    (inst.childrenList u).Nodup := by
  unfold childrenList
  rw [List.nodup_iff_injective_getElem]
  intro i j hEq
  have hi : i.1 < inst.childStart ⟨u.1 + 1, by omega⟩ - inst.childStart ⟨u.1, by omega⟩ := by
    simpa only [List.length_pmap, List.length_range] using i.2
  have hj : j.1 < inst.childStart ⟨u.1 + 1, by omega⟩ - inst.childStart ⟨u.1, by omega⟩ := by
    simpa only [List.length_pmap, List.length_range] using j.2
  simp only [List.getElem_pmap, List.getElem_range] at hEq
  have hhi : inst.childStart ⟨u.1 + 1, by omega⟩ ≤ inst.m - 1 :=
    inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hfin := inst.childList_nodup u
    ⟨inst.childStart ⟨u.1, by omega⟩ + i.1, by omega⟩
    ⟨inst.childStart ⟨u.1, by omega⟩ + j.1, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) hEq
  apply Fin.ext
  have := congrArg Fin.val hfin
  dsimp only at this
  omega

theorem childrenList_length (inst : BoundedLeafInstance) (u : Fin inst.m) :
    (inst.childrenList u).length =
      inst.childStart ⟨u.1 + 1, by omega⟩ - inst.childStart ⟨u.1, by omega⟩ := by
  unfold childrenList; simp

theorem childrenList_getElem (inst : BoundedLeafInstance) (u : Fin inst.m)
    {k : ℕ} (hk : k < (inst.childrenList u).length) :
    (inst.childrenList u)[k]'hk =
      inst.childList ⟨inst.childStart ⟨u.1, by omega⟩ + k, by
        have hlen := inst.childrenList_length u
        have hhi : inst.childStart ⟨u.1 + 1, by omega⟩ ≤ inst.m - 1 :=
          inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
        omega⟩ := by
  unfold childrenList at hk ⊢; dsimp only at hk ⊢; simp

/-- The `OrderedRootedTree` induced by the CSR child lists of `inst`. -/
@[expose] def toOrderedRootedTree (inst : BoundedLeafInstance) :
    OrderedRootedTree inst.T inst.root where
  isTree := inst.rep.isTree
  childrenList := inst.childrenList
  childrenList_nodup := inst.childrenList_nodup
  mem_childrenList_iff := inst.mem_childrenList_iff

/-- Boolean indicator of whether tree node `u` is `rep.top v` for some vertex `v : Fin n`. -/
noncomputable def isTopBool (inst : BoundedLeafInstance) (u : Fin inst.m) : Bool := by
  classical
  exact decide (∃ v : Fin inst.n, inst.rep.top v = u)

theorem isTopBool_eq_true_iff (inst : BoundedLeafInstance) (u : Fin inst.m) :
    inst.isTopBool u = true ↔ ∃ v : Fin inst.n, inst.rep.top v = u := by
  classical
  unfold isTopBool
  simp

/-- Number of nodes in the subtree rooted at `u`. -/
def subtreeSize (inst : BoundedLeafInstance) (u : Fin inst.m) : ℕ :=
  1 + ((inst.childrenList u).attach.map fun c ↦
    inst.subtreeSize c.1).sum
termination_by inst.m - inst.T.dist inst.root u
decreasing_by
  have hc := (inst.mem_childrenList_iff u c.1).mp c.2
  have hdist := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
  have hlt : inst.T.dist inst.root c.1 < inst.m := by
    have := inst.toOrderedRootedTree.dist_lt_card c.1
    simpa only [Fintype.card_fin] using this
  omega

theorem subtreeSize_eq (inst : BoundedLeafInstance) (u : Fin inst.m) :
    inst.subtreeSize u = 1 + ((inst.childrenList u).map inst.subtreeSize).sum := by
  rw [subtreeSize]
  congr 1
  have hmap : ∀ l : List (Fin inst.m),
      (l.attach.map fun c ↦ inst.subtreeSize c.1) = l.map inst.subtreeSize := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih => simp [List.attach_cons]
  rw [hmap]

theorem subtreeSize_eq_card_sector (inst : BoundedLeafInstance) (u : Fin inst.m) :
    inst.subtreeSize u =
      {w : Fin inst.m | inst.rep.isTree.IsAncestor inst.root u w}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  let O := inst.toOrderedRootedTree
  apply O.rec_bottomUp (P := fun v ↦ inst.subtreeSize v =
    (Finset.univ.filter (fun w : Fin inst.m ↦ inst.rep.isTree.IsAncestor inst.root v w)).card)
  intro v ih
  rw [inst.subtreeSize_eq v]
  have hpart : Finset.univ.filter (fun w ↦ inst.rep.isTree.IsAncestor inst.root v w) =
      insert v ((inst.childrenList v).toFinset.biUnion fun c ↦
        Finset.univ.filter (fun w ↦ inst.rep.isTree.IsAncestor inst.root c w)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      List.mem_toFinset, inst.mem_childrenList_iff]
    constructor
    · intro hvw
      by_cases hEq : w = v
      · exact Or.inl hEq
      · right
        obtain ⟨c, ⟨hvc, hcw⟩, _⟩ :=
          (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := v)
            (v := w)).mp ⟨hvw, hEq⟩
        exact ⟨c, hvc, hcw⟩
    · rintro (rfl | ⟨c, hvc, hcw⟩)
      · exact inst.rep.isTree.isAncestor_refl inst.root _
      · exact inst.rep.isTree.isAncestor_trans hvc.isAncestor hcw
  have hv_nmem : v ∉ (inst.childrenList v).toFinset.biUnion fun c ↦
      Finset.univ.filter (fun w ↦ inst.rep.isTree.IsAncestor inst.root c w) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, inst.mem_childrenList_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    intro c hvc hcv
    have hEq := inst.rep.isTree.isAncestor_antisymm hvc.isAncestor hcv
    have hdist := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hvc).2
    rw [← hEq] at hdist; omega
  have hdisj : Set.PairwiseDisjoint ((inst.childrenList v).toFinset : Set (Fin inst.m))
      (fun c ↦ Finset.univ.filter (fun w ↦ inst.rep.isTree.IsAncestor inst.root c w)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (inst.mem_childrenList_iff v c₁).mp (List.mem_toFinset.mp hc₁)
    have h2 := (inst.mem_childrenList_iff v c₂).mp (List.mem_toFinset.mp hc₂)
    exact Set.disjoint_left.mp (inst.rep.isTree.disjoint_sector_of_isChild_ne h1 h2 hne)
      (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  rw [hpart, Finset.card_insert_of_notMem hv_nmem, Finset.card_biUnion hdisj]
  have hsum : ((inst.childrenList v).map inst.subtreeSize).sum =
      ∑ c ∈ (inst.childrenList v).toFinset,
        (Finset.univ.filter (fun w ↦ inst.rep.isTree.IsAncestor inst.root c w)).card := by
    rw [← List.sum_toFinset _ (inst.childrenList_nodup v)]
    refine Finset.sum_congr rfl fun c hc ↦ ih c (List.mem_toFinset.mp hc)
  rw [hsum]; omega

theorem subtreeSize_root (inst : BoundedLeafInstance) :
    inst.subtreeSize inst.root = inst.m := by
  classical
  rw [inst.subtreeSize_eq_card_sector, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hall : Finset.univ.filter
      (fun w : Fin inst.m ↦ inst.rep.isTree.IsAncestor inst.root inst.root w) =
      Finset.univ := by
    ext w
    simp
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- Number of marked (`isTopBool = true`) nodes in the subtree rooted at `u`. -/
@[expose] noncomputable def markedCount (inst : BoundedLeafInstance) (u : Fin inst.m) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin inst.m ↦
    inst.rep.isTree.IsAncestor inst.root u w ∧ inst.isTopBool w = true).card

theorem markedCount_root_le_m (inst : BoundedLeafInstance) :
    inst.markedCount inst.root ≤ inst.m := by
  classical
  unfold markedCount
  calc _ ≤ (Finset.univ : Finset (Fin inst.m)).card := Finset.card_filter_le _ _
    _ = inst.m := Fintype.card_fin inst.m

theorem markedCount_root_le_n (inst : BoundedLeafInstance) :
    inst.markedCount inst.root ≤ inst.n := by
  classical
  unfold markedCount
  have hsub : Finset.univ.filter (fun w : Fin inst.m ↦
      inst.rep.isTree.IsAncestor inst.root inst.root w ∧ inst.isTopBool w = true) ⊆
      Finset.univ.image inst.rep.top := by
    intro w hw
    obtain ⟨_, _, htop⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, rfl⟩ := (inst.isTopBool_eq_true_iff w).mp htop
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  calc _ ≤ (Finset.univ.image inst.rep.top).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin inst.n)).card := Finset.card_image_le
    _ = inst.n := Fintype.card_fin inst.n

end BoundedLeafInstance

/-! ## Existence of CSR instances from arbitrary `BoundedLeafCliqueTreeRep` and `RDVRep` -/

/-- Prefix-sum offset function for a list of lengths. -/
private def prefixSums (lens : List ℕ) (i : ℕ) : ℕ :=
  (lens.take i).sum

private theorem prefixSums_zero (lens : List ℕ) : prefixSums lens 0 = 0 := rfl

private theorem prefixSums_mono (lens : List ℕ) : Monotone (prefixSums lens) := by
  intro a b hab
  unfold prefixSums
  have hsplit : lens.take b = lens.take a ++ (lens.drop a).take (b - a) := by
    rw [← List.take_add, show a + (b - a) = b by omega]
  rw [hsplit, List.sum_append]
  exact Nat.le_add_right _ _

private theorem prefixSums_succ (lens : List ℕ) {i : ℕ} (hi : i < lens.length) :
    prefixSums lens (i + 1) = prefixSums lens i + lens[i] := by
  unfold prefixSums
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

private theorem flatten_getElem_slice {α : Type*} (lists : List (List α)) {u : ℕ}
    (hu : u < lists.length) {k : ℕ} (hk : k < lists[u].length) :
    let flat := lists.flatten
    let lo := prefixSums (lists.map List.length) u
    have hlt : lo + k < flat.length := by
      have hlen : flat.length = (lists.map List.length).sum := List.length_flatten
      have htake : (lists.map List.length).take (u + 1) ++
          (lists.map List.length).drop (u + 1) = lists.map List.length :=
        List.take_append_drop _ _
      have h1 : prefixSums (lists.map List.length) (u + 1) ≤ flat.length := by
        unfold prefixSums
        conv_rhs => rw [hlen, ← htake, List.sum_append]
        exact Nat.le_add_right _ _
      have h2 := prefixSums_succ (lists.map List.length) (i := u) (by simpa using hu)
      simp only [List.getElem_map] at h2
      omega
    flat[lo + k]'hlt = lists[u][k]'hk := by
  induction lists generalizing u with
  | nil => simp at hu
  | cons a as ih =>
    cases u with
    | zero =>
      dsimp only [prefixSums]
      simp only [List.take_zero, List.sum_nil, Nat.zero_add, List.flatten_cons,
        List.getElem_cons_zero]
      exact List.getElem_append_left hk
    | succ u' =>
      dsimp only [prefixSums]
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons,
        List.getElem_cons_succ]
      have hge : a.length ≤ a.length + ((as.map List.length).take u').sum + k := by omega
      rw [List.getElem_append_right hge]
      have hidx : a.length + ((as.map List.length).take u').sum + k - a.length =
          prefixSums (as.map List.length) u' + k := by
        dsimp only [prefixSums]; omega
      simp only [hidx]
      exact ih (by simpa using hu) hk

/-- Every `BoundedLeafCliqueTreeRep` on `Fin n` and `Fin m` (`m ≥ 1`) admits a valid CSR
`BoundedLeafInstance`. -/
theorem exists_boundedLeafInstance_of_rep {n m Δ : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)} {root : Fin m}
    (R : BoundedLeafCliqueTreeRep G T root Δ) :
    ∃ inst : BoundedLeafInstance,
      inst.m = m ∧ inst.n = n ∧ inst.Δ = Δ ∧
      HEq inst.T T ∧ HEq inst.root root ∧ HEq inst.G G ∧ HEq inst.rep R := by
  classical
  -- Build per-node child lists
  let childLists : Fin m → List (Fin m) := fun u ↦
    (Finset.univ.filter (fun c : Fin m ↦ R.isTree.IsChild root u c)).toList
  have hchild_mem : ∀ u c, c ∈ childLists u ↔ R.isTree.IsChild root u c := fun u c ↦ by
    simp [childLists]
  have hchild_nodup : ∀ u, (childLists u).Nodup := fun u ↦ Finset.nodup_toList _
  let cListOfLists : List (List (Fin m)) := List.ofFn childLists
  let cLens : List ℕ := cListOfLists.map List.length
  let cFlat : List (Fin m) := cListOfLists.flatten
  have hcFlat_len : cFlat.length = m - 1 := by
    rw [List.length_flatten]
    have hsum : (cListOfLists.map List.length).sum =
        ∑ u : Fin m, (Finset.univ.filter (fun c : Fin m ↦ R.isTree.IsChild root u c)).card := by
      simp only [cListOfLists, List.map_ofFn, Function.comp_def, List.sum_ofFn, childLists,
        Finset.length_toList]
    rw [hsum]
    -- Every non-root node has a unique parent, so ∑_u |children(u)| = m - 1.
    have hbi : (Finset.univ.biUnion fun u : Fin m ↦
        Finset.univ.filter (fun c : Fin m ↦ R.isTree.IsChild root u c)) =
        Finset.univ.erase root := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨u, huc⟩
        intro hcr
        subst hcr
        have hd := (R.isTree.isChild_iff_adj_and_dist_eq.mp huc).2
        simp only [SimpleGraph.dist_self] at hd
        omega
      · intro hne
        obtain ⟨u, huc, _⟩ := R.isTree.existsUnique_parent (o := root) hne
        exact ⟨u, huc⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun u : Fin m ↦ Finset.univ.filter (fun c : Fin m ↦ R.isTree.IsChild root u c)) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      have hcr : c ≠ root := by
        intro hEq; subst hEq
        have hd := (R.isTree.isChild_iff_adj_and_dist_eq.mp h1).2
        simp only [SimpleGraph.dist_self] at hd; omega
      exact hne ((R.isTree.existsUnique_parent (o := root) hcr).unique h1 h2)
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_erase_of_mem (Finset.mem_univ root),
      Finset.card_univ, Fintype.card_fin]
  -- Build per-vertex leaf lists
  let leafLists : Fin n → List (Fin m) := fun v ↦ (R.leaves v).toList
  let lListOfLists : List (List (Fin m)) := List.ofFn leafLists
  let lLens : List ℕ := lListOfLists.map List.length
  let lFlat : List (Fin m) := lListOfLists.flatten
  have hlFlat_le : lFlat.length ≤ Δ * n := by
    rw [List.length_flatten]
    have hsum : (lListOfLists.map List.length).sum = ∑ v : Fin n, (R.leaves v).card := by
      simp only [lListOfLists, List.map_ofFn, Function.comp_def, List.sum_ofFn, leafLists,
        Finset.length_toList]
    rw [hsum]
    calc ∑ v : Fin n, (R.leaves v).card
        ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ ↦ R.leaves_card_le v
      _ = n * Δ := by simp
      _ = Δ * n := mul_comm n Δ
  let inst : BoundedLeafInstance :=
    { m := m
      hm := hm
      T := T
      root := root
      n := n
      G := G
      Δ := Δ
      rep := R
      childStart := fun i ↦ prefixSums cLens i.1
      childStart_zero := prefixSums_zero cLens
      childStart_mono := fun a b hab ↦ prefixSums_mono cLens hab
      childStart_last := by
        dsimp only [prefixSums, cLens]
        have hlen : (cListOfLists.map List.length).length = m := by simp [cListOfLists]
        rw [List.take_of_length_le (by omega), ← List.length_flatten]
        exact hcFlat_len
      childList := fun i ↦ cFlat[i.1]'(by rw [hcFlat_len]; exact i.2)
      childList_nodup := fun u i j hi1 hi2 hj1 hj2 hEq ↦ by
        dsimp only at hi1 hi2 hj1 hj2
        have hcl_len : cListOfLists.length = m := by simp [cListOfLists]
        have hsucc := prefixSums_succ cLens (i := u.1) (by simp [cLens, cListOfLists])
        have hlen_u : cLens[u.1]'(by simp [cLens, cListOfLists]) = (childLists u).length := by
          simp [cLens, cListOfLists]
        have hps_u : prefixSums cLens (u.1 + 1) = prefixSums cLens u.1 + (childLists u).length := by
          rw [hsucc, hlen_u]
        have hki : i.1 - prefixSums cLens u.1 < (cListOfLists[u.1]'(by omega)).length := by
          simp only [cListOfLists, List.getElem_ofFn, Fin.eta]; omega
        have hkj : j.1 - prefixSums cLens u.1 < (cListOfLists[u.1]'(by omega)).length := by
          simp only [cListOfLists, List.getElem_ofFn, Fin.eta]; omega
        have hgi := flatten_getElem_slice cListOfLists (u := u.1) (by omega) hki
        have hgj := flatten_getElem_slice cListOfLists (u := u.1) (by omega) hkj
        have hgi' : cFlat[i.1]'(by rw [hcFlat_len]; exact i.2) =
          (childLists u)[i.1 - prefixSums cLens u.1]'(by
            simpa [cListOfLists] using hki) := by
          have hid : prefixSums cLens u.1 + (i.1 - prefixSums cLens u.1) = i.1 := by omega
          simpa only [cFlat, cLens, hid, cListOfLists, List.getElem_ofFn] using hgi
        have hgj' : cFlat[j.1]'(by rw [hcFlat_len]; exact j.2) =
          (childLists u)[j.1 - prefixSums cLens u.1]'(by
            simpa [cListOfLists] using hkj) := by
          have hid : prefixSums cLens u.1 + (j.1 - prefixSums cLens u.1) = j.1 := by omega
          simpa only [cFlat, cLens, hid, cListOfLists, List.getElem_ofFn] using hgj
        have hidx_eq := (List.Nodup.getElem_inj_iff (hchild_nodup u)).mp
          (hgi'.symm.trans (hEq.trans hgj'))
        apply Fin.ext; omega
      mem_childSlice_iff := fun u c ↦ by
        rw [← hchild_mem u c]
        have hcl_len : cListOfLists.length = m := by simp [cListOfLists]
        have hsucc := prefixSums_succ cLens (i := u.1) (by simp [cLens, cListOfLists])
        have hlen_u : cLens[u.1]'(by simp [cLens, cListOfLists]) = (childLists u).length := by
          simp [cLens, cListOfLists]
        have hps_u : prefixSums cLens (u.1 + 1) = prefixSums cLens u.1 + (childLists u).length := by
          rw [hsucc, hlen_u]
        constructor
        · intro hc
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
          have hhi_le : prefixSums cLens (u.1 + 1) ≤ m - 1 := by
            have h1 := prefixSums_mono cLens (show u.1 + 1 ≤ m by omega)
            have hlast : prefixSums cLens m = m - 1 := by
              dsimp only [prefixSums, cLens]
              rw [List.take_of_length_le (by simp [cListOfLists]), ← List.length_flatten]
              exact hcFlat_len
            omega
          refine ⟨⟨prefixSums cLens u.1 +
            k, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hg := flatten_getElem_slice cListOfLists (u := u.1) (by omega)
            (k := k) (by simpa [cListOfLists] using hk)
          simpa only [cFlat, cLens, cListOfLists, List.getElem_ofFn] using hg
        · rintro ⟨i, hi1, hi2, rfl⟩
          dsimp only at hi1 hi2
          have hki : i.1 - prefixSums cLens u.1 < (cListOfLists[u.1]'(by omega)).length := by
            simp only [cListOfLists, List.getElem_ofFn, Fin.eta]; omega
          have hg := flatten_getElem_slice cListOfLists (u := u.1) (by omega) hki
          have hid : prefixSums cLens u.1 + (i.1 - prefixSums cLens u.1) = i.1 := by omega
          have hgi' : cFlat[i.1]'(by rw [hcFlat_len]; exact i.2) =
              (childLists u)[i.1 - prefixSums cLens u.1]'(by simpa [cListOfLists] using hki) := by
            simpa only [cFlat, cLens, hid, cListOfLists, List.getElem_ofFn] using hg
          rw [hgi']
          exact List.getElem_mem _
      L := lFlat.length
      hL_le := hlFlat_le
      leafStart := fun i ↦ prefixSums lLens i.1
      leafStart_zero := prefixSums_zero lLens
      leafStart_mono := fun a b hab ↦ prefixSums_mono lLens hab
      leafStart_last := by
        dsimp only [prefixSums, lLens]
        rw [List.take_of_length_le (by simp [lListOfLists]), ← List.length_flatten]
      leafList := fun i ↦ lFlat[i.1]'i.2
      mem_leafSlice_iff := fun v b ↦ by
        have hmem : b ∈ R.leaves v ↔ b ∈ leafLists v := by simp [leafLists]
        rw [hmem]
        have hll_len : lListOfLists.length = n := by simp [lListOfLists]
        have hsucc := prefixSums_succ lLens (i := v.1) (by simp [lLens, lListOfLists])
        have hlen_v : lLens[v.1]'(by simp [lLens, lListOfLists]) = (leafLists v).length := by
          simp [lLens, lListOfLists]
        have hps_v : prefixSums lLens (v.1 + 1) = prefixSums lLens v.1 + (leafLists v).length := by
          rw [hsucc, hlen_v]
        constructor
        · intro hb
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
          have hhi_le : prefixSums lLens (v.1 + 1) ≤ lFlat.length := by
            have h1 := prefixSums_mono lLens (show v.1 + 1 ≤ n by omega)
            have hlast : prefixSums lLens n = lFlat.length := by
              dsimp only [prefixSums, lLens]
              rw [List.take_of_length_le (by simp [lListOfLists]), ← List.length_flatten]
            omega
          refine ⟨⟨prefixSums lLens v.1 +
            k, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hg := flatten_getElem_slice lListOfLists (u := v.1) (by omega)
            (k := k) (by simpa [lListOfLists] using hk)
          simpa only [lFlat, lLens, lListOfLists, List.getElem_ofFn] using hg
        · rintro ⟨i, hi1, hi2, rfl⟩
          dsimp only at hi1 hi2
          have hki : i.1 - prefixSums lLens v.1 < (lListOfLists[v.1]'(by omega)).length := by
            simp only [lListOfLists, List.getElem_ofFn, Fin.eta]; omega
          have hg := flatten_getElem_slice lListOfLists (u := v.1) (by omega) hki
          have hid : prefixSums lLens v.1 + (i.1 - prefixSums lLens v.1) = i.1 := by omega
          have hgi' : lFlat[i.1]'i.2 =
              (leafLists v)[i.1 - prefixSums lLens v.1]'(by simpa [lListOfLists] using hki) := by
            simpa only [lFlat, lLens, hid, lListOfLists, List.getElem_ofFn] using hg
          rw [hgi']
          exact List.getElem_mem _ }
  exact ⟨inst, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Every `RDVRep` on `Fin n` and `Fin m` (`m ≥ 1`) admits a valid CSR `BoundedLeafInstance`
with `Δ = 1` and `L = n`. -/
theorem exists_rdvInstance_of_rep {n m : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)} {root : Fin m}
    (R : RDVRep G T root) :
    ∃ inst : BoundedLeafInstance,
      inst.m = m ∧ inst.n = n ∧ inst.Δ = 1 ∧ inst.L ≤ n ∧
      HEq inst.T T ∧ HEq inst.root root ∧ HEq inst.G G ∧
      HEq inst.rep R.toBoundedLeaf := by
  obtain ⟨inst, hm', hn', hΔ', hT, hr, hG, hrep⟩ :=
    exists_boundedLeafInstance_of_rep hm R.toBoundedLeaf
  exact ⟨inst, hm', hn', hΔ', by simpa [hΔ', hn'] using inst.hL_le, hT, hr, hG, hrep⟩

/-! ## Word-RAM input serialization and static workspace layout -/

/-- Input address storing `inst.m` (`words[k]` lives at `k + 1`, length at `0`). -/
abbrev inMAddr : ℕ := 1
/-- Input address storing `inst.root`. -/ abbrev inRootAddr : ℕ := 2
/-- Input address storing `inst.n`. -/ abbrev inNAddr : ℕ := 3
/-- Input address storing `inst.L`. -/ abbrev inLAddr : ℕ := 4
/-- Base address of `childStart`. -/ abbrev inChildStartBase : ℕ := 5
/-- Base address of `childList`. -/ abbrev inChildListBase (m : ℕ) : ℕ := 6 + m
/-- Base address of `top`. -/ abbrev inTopBase (m : ℕ) : ℕ := 5 + 2 * m
/-- Base of `leafStart`. -/ abbrev inLeafStartBase (m n : ℕ) : ℕ := 5 + 2 * m + n
/-- Base of `leafList`. -/ abbrev inLeafListBase (m n : ℕ) : ℕ := 6 + 2 * m + 2 * n

/-- Total number of words in `encodeBoundedLeafInput inst`. -/
abbrev inputLen (m n L : ℕ) : ℕ := 5 + 2 * m + 2 * n + L

/-- Base address `s₀.frontier = inputLen m n L + 1` of the allocated scratch workspace. -/
abbrev scratchBase (m n L : ℕ) : ℕ := 6 + 2 * m + 2 * n + L

/-- Scratch base for `isTop` flags, relative to `base = scratchBase m n L`. -/
abbrev isTopBase (base : ℕ) : ℕ := base
/-- Scratch base for node depths. -/ abbrev depthBase (base m : ℕ) : ℕ := base + m
/-- Scratch base for `tin`. -/ abbrev tinBase (base m : ℕ) : ℕ := base + 2 * m
/-- Scratch base for `tout`. -/ abbrev toutBase (base m : ℕ) : ℕ := base + 3 * m
/-- Scratch base for `qPos`. -/ abbrev qPosBase (base m : ℕ) : ℕ := base + 4 * m
/-- Base for DFS stack nodes. -/ abbrev dfsStackNodeBase (base m : ℕ) : ℕ := base + 5 * m
/-- Base for DFS cursors. -/ abbrev dfsStackCurBase (base m : ℕ) : ℕ := base + 6 * m
/-- Base for bucket heads. -/ abbrev bucketHeadBase (base m : ℕ) : ℕ := base + 7 * m
/-- Base for active heads. -/ abbrev activeHeadBase (base m : ℕ) : ℕ := base + 8 * m
/-- Base for active tails. -/ abbrev activeTailBase (base m : ℕ) : ℕ := base + 9 * m
/-- Base for bucket nexts. -/ abbrev bucketNextBase (base m : ℕ) : ℕ := base + 10 * m
/-- Base for vertex order. -/ abbrev ordBase (base m n : ℕ) : ℕ := base + 10 * m + n
/-- Base for `invTin`. -/ abbrev invTinBase (base m n : ℕ) : ℕ := base + 10 * m + 2 * n
/-- Base for active nexts. -/ abbrev activeNextBase (base m n : ℕ) : ℕ := base + 10 * m + 4 * n
/-- Base for seg-tree sums. -/ abbrev segSumBase (base m n : ℕ) : ℕ := base + 10 * m + 5 * n
/-- Base for seg-tree maxes. -/ abbrev segMaxBase (base m n : ℕ) : ℕ := base + 10 * m + 13 * n + 2
/-- Output count offset. -/ abbrev outCountAt (base m n : ℕ) : ℕ := base + 10 * m + 21 * n + 4
/-- Output pairs offset. -/ abbrev outPairsAt (base m n : ℕ) : ℕ := base + 10 * m + 21 * n + 5
/-- Output address holding the number `k` of matched edges (`0 ≤ 2 * k ≤ n`). -/
@[expose] def outCountAddr (m n L : ℕ) : ℕ := scratchBase m n L + 10 * m + 21 * n + 4
/-- Base address holding the `2 * k` matched vertex endpoints `u₀, w₀, u₁, w₁, …`. -/
@[expose] def outPairsBase (m n L : ℕ) : ℕ := scratchBase m n L + 10 * m + 21 * n + 5

/-- Total scratch words allocated by the Word-RAM algorithm. -/
abbrev scratchSize (m n : ℕ) : ℕ := 10 * m + 22 * n + 5

/-- Total memory frontier (`= scratchBase m n L + scratchSize m n = 12 * m + 24 * n + L + 11`)
needed by the Word-RAM matching algorithm. -/
@[expose] def rdvWorkspace (m n L : ℕ) : ℕ :=
  12 * m + 24 * n + L + 11

theorem scratchBase_add_scratchSize (m n L : ℕ) :
    scratchBase m n L + scratchSize m n = rdvWorkspace m n L := by
  dsimp only [scratchBase, scratchSize, rdvWorkspace]
  omega

/-- Address formula for `rdvWorkspace`. -/
theorem rdvWorkspace_eq (m n L : ℕ) : rdvWorkspace m n L = 12 * m + 24 * n + L + 11 := rfl

/-- Address formula for `outCountAddr`. -/
theorem outCountAddr_eq (m n L : ℕ) :
    outCountAddr m n L = scratchBase m n L + 10 * m + 21 * n + 4 := rfl

/-- Address formula for `outPairsBase`. -/
theorem outPairsBase_eq (m n L : ℕ) :
    outPairsBase m n L = scratchBase m n L + 10 * m + 21 * n + 5 := rfl

theorem inMAddr_eq : inMAddr = 1 := rfl
theorem inRootAddr_eq : inRootAddr = 2 := rfl
theorem inNAddr_eq : inNAddr = 3 := rfl
theorem inLAddr_eq : inLAddr = 4 := rfl
theorem inChildStartBase_eq : inChildStartBase = 5 := rfl
theorem inChildListBase_eq (m : ℕ) : inChildListBase m = 6 + m := rfl
theorem inTopBase_eq (m : ℕ) : inTopBase m = 5 + 2 * m := rfl
theorem inLeafStartBase_eq (m n : ℕ) : inLeafStartBase m n = 5 + 2 * m + n := rfl
theorem inLeafListBase_eq (m n : ℕ) : inLeafListBase m n = 6 + 2 * m + 2 * n := rfl
theorem inputLen_eq (m n L : ℕ) : inputLen m n L = 5 + 2 * m + 2 * n + L := rfl
theorem scratchBase_eq (m n L : ℕ) : scratchBase m n L = 6 + 2 * m + 2 * n + L := rfl
theorem scratchSize_eq (m n : ℕ) : scratchSize m n = 10 * m + 22 * n + 5 := rfl
theorem isTopBase_eq (base : ℕ) : isTopBase base = base := rfl
theorem depthBase_eq (base m : ℕ) : depthBase base m = base + m := rfl
theorem tinBase_eq (base m : ℕ) : tinBase base m = base + 2 * m := rfl
theorem toutBase_eq (base m : ℕ) : toutBase base m = base + 3 * m := rfl
theorem qPosBase_eq (base m : ℕ) : qPosBase base m = base + 4 * m := rfl
theorem dfsStackNodeBase_eq (base m : ℕ) : dfsStackNodeBase base m = base + 5 * m := rfl
theorem dfsStackCurBase_eq (base m : ℕ) : dfsStackCurBase base m = base + 6 * m := rfl
theorem bucketHeadBase_eq (base m : ℕ) : bucketHeadBase base m = base + 7 * m := rfl
theorem activeHeadBase_eq (base m : ℕ) : activeHeadBase base m = base + 8 * m := rfl
theorem activeTailBase_eq (base m : ℕ) : activeTailBase base m = base + 9 * m := rfl
theorem bucketNextBase_eq (base m : ℕ) : bucketNextBase base m = base + 10 * m := rfl
theorem ordBase_eq (base m n : ℕ) : ordBase base m n = base + 10 * m + n := rfl
theorem invTinBase_eq (base m n : ℕ) : invTinBase base m n = base + 10 * m + 2 * n := rfl
theorem activeNextBase_eq (base m n : ℕ) : activeNextBase base m n = base + 10 * m + 4 * n := rfl
theorem segSumBase_eq (base m n : ℕ) : segSumBase base m n = base + 10 * m + 5 * n := rfl
theorem segMaxBase_eq (base m n : ℕ) : segMaxBase base m n = base + 10 * m + 13 * n + 2 := rfl
theorem outCountAt_eq (base m n : ℕ) : outCountAt base m n = base + 10 * m + 21 * n + 4 := rfl
theorem outPairsAt_eq (base m n : ℕ) : outPairsAt base m n = base + 10 * m + 21 * n + 5 := rfl

/-- Serialize a `BoundedLeafInstance` into a flat `List ℕ` of length `inputLen m n L`. -/
@[expose] noncomputable def encodeBoundedLeafInput (inst : BoundedLeafInstance) : List ℕ :=
  [inst.m, inst.root.1, inst.n, inst.L] ++
    List.ofFn (fun i : Fin (inst.m + 1) ↦ inst.childStart i) ++
    List.ofFn (fun i : Fin (inst.m - 1) ↦ (inst.childList i).1) ++
    List.ofFn (fun v : Fin inst.n ↦ (inst.rep.top v).1) ++
    List.ofFn (fun i : Fin (inst.n + 1) ↦ inst.leafStart i) ++
    List.ofFn (fun i : Fin inst.L ↦ (inst.leafList i).1)

theorem length_encodeBoundedLeafInput (inst : BoundedLeafInstance) :
    (encodeBoundedLeafInput inst).length = inputLen inst.m inst.n inst.L := by
  have hm := inst.hm
  simp only [encodeBoundedLeafInput, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn, inputLen]
  omega

theorem inputFits_encodeBoundedLeafInput (inst : BoundedLeafInstance) {w : ℕ}
    (hw : Fits w (rdvWorkspace inst.m inst.n inst.L)) :
    InputFits w (encodeBoundedLeafInput inst) := by
  have hm := inst.hm
  have hfit : ∀ y ≤ rdvWorkspace inst.m inst.n inst.L, Fits w y := fun y hy ↦ hw.of_le hy
  refine ⟨hfit _ (by
      rw [length_encodeBoundedLeafInput]
      dsimp only [inputLen, rdvWorkspace]
      omega),
    fun x hx ↦ ?_⟩
  unfold encodeBoundedLeafInput at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hx
  rcases hx with (((((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨v, rfl⟩) | ⟨i, rfl⟩) |
    ⟨i, rfl⟩
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · have hle : inst.childStart i ≤ inst.m - 1 :=
      inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
    exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)
  · have hle : inst.leafStart i ≤ inst.L :=
      inst.leafStart_last ▸ inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
    exact hfit _ (by unfold rdvWorkspace; omega)
  · exact hfit _ (by unfold rdvWorkspace; omega)

/-- Predicate asserting that memory `s` still holds the intact read-only input region of `inst`. -/
@[expose] def InputLoaded (inst : BoundedLeafInstance) (s : Memory.State) : Prop :=
  s.mem inMAddr = inst.m ∧
  s.mem inRootAddr = inst.root.1 ∧
  s.mem inNAddr = inst.n ∧
  s.mem inLAddr = inst.L ∧
  (∀ i : Fin (inst.m + 1), s.mem (inChildStartBase + i.1) = inst.childStart i) ∧
  (∀ i : Fin (inst.m - 1), s.mem (inChildListBase inst.m + i.1) = (inst.childList i).1) ∧
  (∀ v : Fin inst.n, s.mem (inTopBase inst.m + v.1) = (inst.rep.top v).1) ∧
  (∀ i : Fin (inst.n + 1), s.mem (inLeafStartBase inst.m inst.n + i.1) = inst.leafStart i) ∧
  (∀ i : Fin inst.L, s.mem (inLeafListBase inst.m inst.n + i.1) = (inst.leafList i).1)

theorem inputLoaded_init (inst : BoundedLeafInstance) :
    InputLoaded inst (Memory.State.init (encodeBoundedLeafInput inst)) := by
  have hm := inst.hm
  have hmem : ∀ (k : ℕ) (hk : k < (encodeBoundedLeafInput inst).length),
      (Memory.State.init (encodeBoundedLeafInput inst)).mem (k + 1) =
        (encodeBoundedLeafInput inst)[k]'hk := by
    intro k hk
    simp [Memory.State.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hlen : (encodeBoundedLeafInput inst).length = 5 + 2 * inst.m + 2 * inst.n + inst.L :=
    length_encodeBoundedLeafInput inst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [encodeBoundedLeafInput, inMAddr] using hmem 0 (by omega)
  · simpa [encodeBoundedLeafInput, inRootAddr] using hmem 1 (by omega)
  · simpa [encodeBoundedLeafInput, inNAddr] using hmem 2 (by omega)
  · simpa [encodeBoundedLeafInput, inLAddr] using hmem 3 (by omega)
  · intro i
    have h := hmem (4 + i.1) (by omega)
    rw [show 4 + i.1 + 1 = inChildStartBase + i.1 by dsimp only [inChildStartBase]; omega] at h
    rw [h]
    unfold encodeBoundedLeafInput
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp), List.getElem_ofFn]
    congr 1; apply Fin.ext; simp only [List.length_cons, List.length_nil]; omega
  · intro i
    have h := hmem (5 + inst.m + i.1) (by omega)
    rw [show 5 + inst.m + i.1 + 1 = inChildListBase inst.m + i.1 by
      dsimp only [inChildListBase]; omega] at h
    rw [h]
    unfold encodeBoundedLeafInput
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
      List.getElem_ofFn]
    congr 2; apply Fin.ext
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega
  · intro v
    have h := hmem (4 + 2 * inst.m + v.1) (by omega)
    rw [show 4 + 2 * inst.m + v.1 + 1 = inTopBase inst.m + v.1 by
      dsimp only [inTopBase]; omega] at h
    rw [h]
    unfold encodeBoundedLeafInput
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    congr 2; apply Fin.ext
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega
  · intro i
    have h := hmem (4 + 2 * inst.m + inst.n + i.1) (by omega)
    rw [show 4 + 2 * inst.m + inst.n + i.1 + 1 = inLeafStartBase inst.m inst.n + i.1 by
      dsimp only [inLeafStartBase]; omega] at h
    rw [h]
    unfold encodeBoundedLeafInput
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
      List.getElem_ofFn]
    congr 1; apply Fin.ext
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega
  · intro i
    have h := hmem (5 + 2 * inst.m + 2 * inst.n + i.1) (by omega)
    rw [show 5 + 2 * inst.m + 2 * inst.n + i.1 + 1 = inLeafListBase inst.m inst.n + i.1 by
      dsimp only [inLeafListBase]; omega] at h
    rw [h]
    unfold encodeBoundedLeafInput
    rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    congr 2; apply Fin.ext
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega

theorem inputLoaded_of_mem_eq {inst : BoundedLeafInstance} {s₁ s₂ : Memory.State}
    (h : InputLoaded inst s₁)
    (heq : ∀ a < scratchBase inst.m inst.n inst.L, s₂.mem a = s₁.mem a) :
    InputLoaded inst s₂ := by
  have hm := inst.hm
  dsimp only [scratchBase] at heq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨by rw [heq _ (by dsimp only [inMAddr]; omega), h1],
    by rw [heq _ (by dsimp only [inRootAddr]; omega), h2],
    by rw [heq _ (by dsimp only [inNAddr]; omega), h3],
    by rw [heq _ (by dsimp only [inLAddr]; omega), h4],
    fun i ↦ by rw [heq _ (by dsimp only [inChildStartBase]; omega), h5 i],
    fun i ↦ by rw [heq _ (by dsimp only [inChildListBase]; omega), h6 i],
    fun v ↦ by rw [heq _ (by dsimp only [inTopBase]; omega), h7 v],
    fun i ↦ by rw [heq _ (by dsimp only [inLeafStartBase]; omega), h8 i],
    fun i ↦ by rw [heq _ (by dsimp only [inLeafListBase]; omega), h9 i]⟩

/-! ## Pure recursive compressed Euler tour over CSR child lists -/

/-- State produced by the pure compressed Euler DFS over a subtree of `inst`. -/
structure EulerState (m : ℕ) where
  /-- Current compressed Euler timer. -/
  timer : ℕ
  /-- Entry time of each marked tree node. -/
  tin : Fin m → ℕ
  /-- Exit time of each marked tree node. -/
  tout : Fin m → ℕ
  /-- Query position of each tree node. -/
  qPos : Fin m → ℕ

namespace BoundedLeafInstance

/-- Pure recursive compressed Euler DFS over the subtree rooted at `u`, matching the exact visit
order of `inst.childrenList`. -/
@[expose] noncomputable def eulerRec (inst : BoundedLeafInstance) (u : Fin inst.m)
    (st : EulerState inst.m) : EulerState inst.m :=
  let t0 := st.timer
  let isT := inst.isTopBool u
  let t1 := if isT then t0 + 1 else t0
  let tin1 := if isT then Function.update st.tin u t0 else st.tin
  let qPos1 := Function.update st.qPos u t1
  let st1 : EulerState inst.m := ⟨t1, tin1, st.tout, qPos1⟩
  let st2 := (inst.childrenList u).attach.foldl
    (fun acc c ↦ inst.eulerRec c.1 acc) st1
  if isT then
    ⟨st2.timer + 1, st2.tin, Function.update st2.tout u st2.timer, st2.qPos⟩
  else
    st2
termination_by inst.m - inst.T.dist inst.root u
decreasing_by
  have hc := (inst.mem_childrenList_iff u c.1).mp c.2
  have hdist := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
  have hlt : inst.T.dist inst.root c.1 < inst.m := by
    have := inst.toOrderedRootedTree.dist_lt_card c.1
    simpa only [Fintype.card_fin] using this
  omega

/-- Key invariants of `eulerRec u st`:
1. `timer` advances by exactly `2 * markedCount u`.
2. Nodes outside `sector(u)` are untouched.
3. For every marked `w` in `sector(u)`, `st.timer ≤ tin w < tout w < st'.timer`.
4. For every `b` in `sector(u)`, `st.timer ≤ qPos b ≤ st'.timer` (and `tin u < qPos b ≤ tout u`
   when `isTopBool u = true`).
5. Pairwise nesting, disjointness, and injectivity hold on `sector(u)`. -/
theorem eulerRec_spec (inst : BoundedLeafInstance) (u : Fin inst.m) :
    ∀ st : EulerState inst.m,
      let st' := inst.eulerRec u st
      let anc := inst.rep.isTree.IsAncestor inst.root
      st'.timer = st.timer + 2 * inst.markedCount u ∧
      (∀ w, ¬anc u w → st'.tin w = st.tin w ∧ st'.tout w = st.tout w ∧ st'.qPos w = st.qPos w) ∧
      (∀ w, anc u w → inst.isTopBool w = true →
        st.timer ≤ st'.tin w ∧ st'.tin w < st'.tout w ∧ st'.tout w < st'.timer) ∧
      (∀ b, anc u b → st.timer ≤ st'.qPos b ∧ st'.qPos b ≤ st'.timer) ∧
      (∀ w₁ w₂, anc u w₁ → anc u w₂ → inst.isTopBool w₁ = true → inst.isTopBool w₂ = true →
        (st'.tin w₁ = st'.tin w₂ → w₁ = w₂) ∧
        (st'.tout w₁ = st'.tout w₂ → w₁ = w₂) ∧
        st'.tin w₁ ≠ st'.tout w₂ ∧
        (anc w₁ w₂ ↔ st'.tin w₁ ≤ st'.tin w₂ ∧ st'.tout w₂ ≤ st'.tout w₁) ∧
        (¬anc w₁ w₂ → ¬anc w₂ w₁ → st'.tout w₁ < st'.tin w₂ ∨ st'.tout w₂ < st'.tin w₁)) ∧
      (∀ w b, anc u w → anc u b → inst.isTopBool w = true →
        (anc w b ↔ st'.tin w < st'.qPos b ∧ st'.qPos b ≤ st'.tout w)) := by
  classical
  let O := inst.toOrderedRootedTree
  let anc := inst.rep.isTree.IsAncestor inst.root
  apply O.rec_bottomUp (P := fun v ↦ ∀ st : EulerState inst.m,
    let st' := inst.eulerRec v st
    st'.timer = st.timer + 2 * inst.markedCount v ∧
    (∀ w, ¬anc v w → st'.tin w = st.tin w ∧ st'.tout w = st.tout w ∧ st'.qPos w = st.qPos w) ∧
    (∀ w, anc v w → inst.isTopBool w = true →
      st.timer ≤ st'.tin w ∧ st'.tin w < st'.tout w ∧ st'.tout w < st'.timer) ∧
    (∀ b, anc v b → st.timer ≤ st'.qPos b ∧ st'.qPos b ≤ st'.timer) ∧
    (∀ w₁ w₂, anc v w₁ → anc v w₂ → inst.isTopBool w₁ = true → inst.isTopBool w₂ = true →
      (st'.tin w₁ = st'.tin w₂ → w₁ = w₂) ∧
      (st'.tout w₁ = st'.tout w₂ → w₁ = w₂) ∧
      st'.tin w₁ ≠ st'.tout w₂ ∧
      (anc w₁ w₂ ↔ st'.tin w₁ ≤ st'.tin w₂ ∧ st'.tout w₂ ≤ st'.tout w₁) ∧
      (¬anc w₁ w₂ → ¬anc w₂ w₁ → st'.tout w₁ < st'.tin w₂ ∨ st'.tout w₂ < st'.tin w₁)) ∧
    (∀ w b, anc v w → anc v b → inst.isTopBool w = true →
      (anc w b ↔ st'.tin w < st'.qPos b ∧ st'.qPos b ≤ st'.tout w)))
  intro v ih st
  -- Unfold `eulerRec v st`
  rw [eulerRec]
  set t0 := st.timer
  set isT := inst.isTopBool v
  set t1 := if isT then t0 + 1 else t0
  set tin1 := if isT then Function.update st.tin v t0 else st.tin
  set qPos1 := Function.update st.qPos v t1
  set st1 : EulerState inst.m := ⟨t1, tin1, st.tout, qPos1⟩
  -- Rewrite attached foldl to plain foldl
  have hfold_eq : ∀ (l : List (Fin inst.m)) (hl : ∀ c ∈ l, c ∈ inst.childrenList v)
      (init : EulerState inst.m),
      l.attach.foldl (fun acc c ↦ inst.eulerRec c.1 acc) init =
        l.foldl (fun acc c ↦ inst.eulerRec c acc) init := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a as ihl =>
      intro hl init
      simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
      exact ihl (fun c hc ↦ hl c (List.mem_cons_of_mem a hc)) (inst.eulerRec a init)
  -- Helper: fold over any nodup sublist `cs ⊆ childrenList v`
  have hfold_spec : ∀ (cs : List (Fin inst.m)),
      cs.Nodup → (∀ c ∈ cs, c ∈ inst.childrenList v) → ∀ init : EulerState inst.m,
      let fin := cs.foldl (fun acc c ↦ inst.eulerRec c acc) init
      fin.timer = init.timer + 2 * (cs.map inst.markedCount).sum ∧
      (∀ w, (∀ c ∈ cs, ¬anc c w) →
        fin.tin w = init.tin w ∧ fin.tout w = init.tout w ∧ fin.qPos w = init.qPos w) ∧
      (∀ w, (∃ c ∈ cs, anc c w) → inst.isTopBool w = true →
        init.timer ≤ fin.tin w ∧ fin.tin w < fin.tout w ∧ fin.tout w < fin.timer) ∧
      (∀ b, (∃ c ∈ cs, anc c b) → init.timer ≤ fin.qPos b ∧ fin.qPos b ≤ fin.timer) ∧
      (∀ w₁ w₂, (∃ c ∈ cs, anc c w₁) → (∃ c ∈ cs, anc c w₂) →
        inst.isTopBool w₁ = true → inst.isTopBool w₂ = true →
        (fin.tin w₁ = fin.tin w₂ → w₁ = w₂) ∧
        (fin.tout w₁ = fin.tout w₂ → w₁ = w₂) ∧
        fin.tin w₁ ≠ fin.tout w₂ ∧
        (anc w₁ w₂ ↔ fin.tin w₁ ≤ fin.tin w₂ ∧ fin.tout w₂ ≤ fin.tout w₁) ∧
        (¬anc w₁ w₂ → ¬anc w₂ w₁ → fin.tout w₁ < fin.tin w₂ ∨ fin.tout w₂ < fin.tin w₁)) ∧
      (∀ w b, (∃ c ∈ cs, anc c w) → (∃ c ∈ cs, anc c b) → inst.isTopBool w = true →
        (anc w b ↔ fin.tin w < fin.qPos b ∧ fin.qPos b ≤ fin.tout w)) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ init
      refine ⟨by simp, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> simp
    | cons c rest ihcs =>
      intro hnod hsub init
      obtain ⟨hc_nmem, hrest_nod⟩ := List.nodup_cons.mp hnod
      have hc_mem : c ∈ inst.childrenList v := hsub c List.mem_cons_self
      have hrest_sub : ∀ x ∈ rest, x ∈ inst.childrenList v := fun x hx ↦
        hsub x (List.mem_cons_of_mem c hx)
      have hc_child : inst.rep.isTree.IsChild inst.root v c :=
        (inst.mem_childrenList_iff v c).mp hc_mem
      have hdisj_c_rest : ∀ x ∈ rest, ∀ w, anc c w → ¬anc x w := by
        intro x hx w hcw hxw
        have hx_child := (inst.mem_childrenList_iff v x).mp (hrest_sub x hx)
        have hne : c ≠ x := fun h ↦ hc_nmem (h ▸ hx)
        exact Set.disjoint_left.mp
          (inst.rep.isTree.disjoint_sector_of_isChild_ne hc_child hx_child hne) hcw hxw
      set mid := inst.eulerRec c init with hmid_def
      obtain ⟨hm_tm, hm_out, hm_in, hm_q, hm_pair, hm_anc⟩ := ih c hc_mem init
      simp only [← hmid_def] at hm_tm hm_out hm_in hm_q hm_pair hm_anc
      obtain ⟨hf_tm, hf_out, hf_in, hf_q, hf_pair, hf_anc⟩ := ihcs hrest_nod hrest_sub mid
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      set fin := rest.foldl (fun acc x ↦ inst.eulerRec x acc) mid
      have hmid_pres : ∀ w, anc c w →
          fin.tin w = mid.tin w ∧ fin.tout w = mid.tout w ∧ fin.qPos w = mid.qPos w :=
        fun w hcw ↦ hf_out w (fun x hx ↦ hdisj_c_rest x hx w hcw)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hnone
        have h1 := hm_out w (hnone c List.mem_cons_self)
        have h2 := hf_out w (fun x hx ↦ hnone x (List.mem_cons_of_mem c hx))
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
      · rintro w ⟨x, hx, hxw⟩ hwT
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hp := hmid_pres w hxw
          have h1 := hm_in w hxw hwT
          rw [hp.1, hp.2.1]; omega
        · have h1 := hf_in w ⟨x, hxr, hxw⟩ hwT
          omega
      · rintro b ⟨x, hx, hxb⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hp := hmid_pres b hxb
          have h1 := hm_q b hxb
          rw [hp.2.2]; omega
        · have h1 := hf_q b ⟨x, hxr, hxb⟩
          omega
      · rintro w₁ w₂ ⟨x₁, hx₁, hw₁⟩ ⟨x₂, hx₂, hw₂⟩ hT₁ hT₂
        rcases List.mem_cons.mp hx₁ with rfl | hx₁r <;>
        rcases List.mem_cons.mp hx₂ with rfl | hx₂r
        · have hp₁ := hmid_pres w₁ hw₁
          have hp₂ := hmid_pres w₂ hw₂
          rw [hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1]
          exact hm_pair w₁ w₂ hw₁ hw₂ hT₁ hT₂
        · have hp₁ := hmid_pres w₁ hw₁
          have h1 := hm_in w₁ hw₁ hT₁
          have h2 := hf_in w₂ ⟨x₂, hx₂r, hw₂⟩ hT₂
          have hna12 : ¬anc w₁ w₂ := fun h ↦
            hdisj_c_rest x₂ hx₂r w₂ (inst.rep.isTree.isAncestor_trans hw₁ h) hw₂
          have hna21 : ¬anc w₂ w₁ := fun h ↦
            hdisj_c_rest x₂ hx₂r w₁ hw₁ (inst.rep.isTree.isAncestor_trans hw₂ h)
          rw [hp₁.1, hp₁.2.1]
          refine ⟨by omega, by omega, by omega, ⟨fun h ↦ (hna12 h).elim, by omega⟩,
            fun _ _ ↦ Or.inl (by omega)⟩
        · have hp₂ := hmid_pres w₂ hw₂
          have h1 := hf_in w₁ ⟨x₁, hx₁r, hw₁⟩ hT₁
          have h2 := hm_in w₂ hw₂ hT₂
          have hna12 : ¬anc w₁ w₂ := fun h ↦
            hdisj_c_rest x₁ hx₁r w₂ hw₂ (inst.rep.isTree.isAncestor_trans hw₁ h)
          have hna21 : ¬anc w₂ w₁ := fun h ↦
            hdisj_c_rest x₁ hx₁r w₁ (inst.rep.isTree.isAncestor_trans hw₂ h) hw₁
          rw [hp₂.1, hp₂.2.1]
          refine ⟨by omega, by omega, by omega, ⟨fun h ↦ (hna12 h).elim, by omega⟩,
            fun _ _ ↦ Or.inr (by omega)⟩
        · exact hf_pair w₁ w₂ ⟨x₁, hx₁r, hw₁⟩ ⟨x₂, hx₂r, hw₂⟩ hT₁ hT₂
      · rintro w b ⟨x₁, hx₁, hxw⟩ ⟨x₂, hx₂, hxb⟩ hwT
        rcases List.mem_cons.mp hx₁ with rfl | hx₁r <;>
        rcases List.mem_cons.mp hx₂ with rfl | hx₂r
        · have hp₁ := hmid_pres w hxw
          have hp₂ := hmid_pres b hxb
          rw [hp₁.1, hp₁.2.1, hp₂.2.2]
          exact hm_anc w b hxw hxb hwT
        · have hp₁ := hmid_pres w hxw
          have h1 := hm_in w hxw hwT
          have h2 := hf_q b ⟨x₂, hx₂r, hxb⟩
          have hna : ¬anc w b := fun h ↦
            hdisj_c_rest x₂ hx₂r b (inst.rep.isTree.isAncestor_trans hxw h) hxb
          rw [hp₁.1, hp₁.2.1]
          exact ⟨fun h ↦ (hna h).elim, by omega⟩
        · have hp₂ := hmid_pres b hxb
          have h1 := hf_in w ⟨x₁, hx₁r, hxw⟩ hwT
          have h2 := hm_q b hxb
          have hna : ¬anc w b := fun h ↦
            hdisj_c_rest x₁ hx₁r b hxb (inst.rep.isTree.isAncestor_trans hxw h)
          rw [hp₂.2.2]
          exact ⟨fun h ↦ (hna h).elim, by omega⟩
        · exact hf_anc w b ⟨x₁, hx₁r, hxw⟩ ⟨x₂, hx₂r, hxb⟩ hwT
  -- Apply `hfold_spec` to `inst.childrenList v`
  rw [hfold_eq (inst.childrenList v) (fun _ h ↦ h) st1]
  set st2 := (inst.childrenList v).foldl (fun acc c ↦ inst.eulerRec c acc) st1 with hst2_def
  obtain ⟨hf_tm, hf_out, hf_in, hf_q, hf_pair, hf_anc⟩ :=
    hfold_spec (inst.childrenList v) (inst.childrenList_nodup v) (fun _ h ↦ h) st1
  simp only [← hst2_def] at hf_tm hf_out hf_in hf_q hf_pair hf_anc
  -- Decompose `markedCount v` over `v` and its children
  have hmc_eq : inst.markedCount v =
      (if isT then 1 else 0) + ((inst.childrenList v).map inst.markedCount).sum := by
    have hpart : Finset.univ.filter (fun w ↦ anc v w ∧ inst.isTopBool w = true) =
        (if isT then {v} else ∅) ∪
          ((inst.childrenList v).toFinset.biUnion fun c ↦
            Finset.univ.filter (fun w ↦ anc c w ∧ inst.isTopBool w = true)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_biUnion, List.mem_toFinset, inst.mem_childrenList_iff]
      constructor
      · rintro ⟨hvw, hwT⟩
        by_cases hEq : w = v
        · subst hEq; left; simp [isT, hwT]
        · right
          obtain ⟨c, ⟨hvc, hcw⟩, _⟩ :=
            (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := v)
              (v := w)).mp ⟨hvw, hEq⟩
          exact ⟨c, hvc, hcw, hwT⟩
      · rintro (hl | ⟨c, hvc, hcw, hwT⟩)
        · split_ifs at hl with hT
          · rw [Finset.mem_singleton.mp hl]
            exact ⟨inst.rep.isTree.isAncestor_refl inst.root v, hT⟩
          · exact (Finset.notMem_empty w hl).elim
        · exact ⟨inst.rep.isTree.isAncestor_trans hvc.isAncestor hcw, hwT⟩
    have hv_nmem : ∀ w ∈ (if isT then ({v} : Finset (Fin inst.m)) else ∅),
        w ∉ (inst.childrenList v).toFinset.biUnion fun c ↦
          Finset.univ.filter (fun w ↦ anc c w ∧ inst.isTopBool w = true) := by
      intro w hw hmem
      have hwv : w = v := by
        by_cases hT : isT = true
        · rw [ite_eq_left hT] at hw; exact Finset.mem_singleton.mp hw
        · rw [ite_eq_right hT] at hw; exact (Finset.notMem_empty w hw).elim
      subst hwv
      simp only [Finset.mem_biUnion, List.mem_toFinset, inst.mem_childrenList_iff,
        Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨c, hvc, hcv, _⟩ := hmem
      have hEq := inst.rep.isTree.isAncestor_antisymm hvc.isAncestor hcv
      have hd := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hvc).2
      rw [← hEq] at hd; omega
    have hdisj_v : Disjoint (if isT then ({v} : Finset (Fin inst.m)) else ∅)
        ((inst.childrenList v).toFinset.biUnion fun c ↦
          Finset.univ.filter (fun w ↦ anc c w ∧ inst.isTopBool w = true)) :=
      Finset.disjoint_left.mpr hv_nmem
    have hdisj_c : Set.PairwiseDisjoint ((inst.childrenList v).toFinset : Set (Fin inst.m))
        (fun c ↦ Finset.univ.filter (fun w ↦ anc c w ∧ inst.isTopBool w = true)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (inst.mem_childrenList_iff v c₁).mp (List.mem_toFinset.mp hc₁)
      have h2 := (inst.mem_childrenList_iff v c₂).mp (List.mem_toFinset.mp hc₂)
      exact Set.disjoint_left.mp (inst.rep.isTree.disjoint_sector_of_isChild_ne h1 h2 hne)
        (Finset.mem_filter.mp hw1).2.1 (Finset.mem_filter.mp hw2).2.1
    have hcard_l : (if isT then ({v} : Finset (Fin inst.m)) else ∅).card =
      if isT then 1 else 0 := by
      split_ifs <;> simp
    have hsum_c : ((inst.childrenList v).map inst.markedCount).sum =
        ∑ c ∈ (inst.childrenList v).toFinset,
          (Finset.univ.filter (fun w ↦ anc c w ∧ inst.isTopBool w = true)).card := by
      rw [← List.sum_toFinset _ (inst.childrenList_nodup v)]; rfl
    conv_lhs => unfold markedCount
    rw [hpart, Finset.card_union_of_disjoint hdisj_v, Finset.card_biUnion hdisj_c,
      hcard_l, hsum_c]
  -- Helper: any descendant `w` of `v` with `w ≠ v` lies in some child `c ∈ childrenList v`
  have hdesc_child : ∀ w, anc v w → w ≠ v → ∃ c ∈ inst.childrenList v, anc c w := by
    intro w hvw hne
    obtain ⟨c, ⟨hvc, hcw⟩, _⟩ :=
      (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := v)
        (v := w)).mp ⟨hvw, hne⟩
    exact ⟨c, (inst.mem_childrenList_iff v c).mpr hvc, hcw⟩
  have hnot_child_v : ∀ c ∈ inst.childrenList v, ¬anc c v := by
    intro c hc hcv
    have hvc := (inst.mem_childrenList_iff v c).mp hc
    have hEq := inst.rep.isTree.isAncestor_antisymm hvc.isAncestor hcv
    have hd := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hvc).2
    rw [← hEq] at hd; omega
  have hv_pres := hf_out v hnot_child_v
  -- Combine `v` with children for both `isT = true` and `isT = false`
  by_cases hT : isT = true
  · simp only [hT, ↓reduceIte]
    have ht1 : t1 = t0 + 1 := by simp [t1, hT]
    have htin_v : st2.tin v = t0 := by
      rw [hv_pres.1]; simp [st1, tin1, hT]
    have hqPos_v : st2.qPos v = t0 + 1 := by
      rw [hv_pres.2.2]; simp [st1, qPos1, ht1]
    have htm_end : st2.timer + 1 = t0 + 2 * inst.markedCount v := by
      simp only [hT, ↓reduceIte] at hmc_eq
      dsimp only [st1] at hf_tm
      omega
    refine ⟨htm_end, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hnw
      have hne : w ≠ v := fun h ↦ hnw (h ▸ inst.rep.isTree.isAncestor_refl inst.root v)
      have hnc : ∀ c ∈ inst.childrenList v, ¬anc c w := fun c hc hcw ↦
        hnw (inst.rep.isTree.isAncestor_trans
          ((inst.mem_childrenList_iff v c).mp hc).isAncestor hcw)
      have hp := hf_out w hnc
      refine ⟨?_, ?_, ?_⟩
      · rw [hp.1]; simp [st1, tin1, hT, Function.update_of_ne hne]
      · rw [Function.update_of_ne hne, hp.2.1]
      · rw [hp.2.2]; simp [st1, qPos1, Function.update_of_ne hne]
    · intro w hvw hwT
      by_cases hEq : w = v
      · subst hEq
        rw [htin_v, Function.update_self]; dsimp only [st1] at hf_tm; omega
      · have h1 := hf_in w (hdesc_child w hvw hEq) hwT
        rw [Function.update_of_ne hEq]; dsimp only [st1] at h1; omega
    · intro b hvb
      by_cases hEq : b = v
      · subst hEq
        rw [hqPos_v]; dsimp only [st1] at hf_tm; omega
      · have h1 := hf_q b (hdesc_child b hvb hEq)
        dsimp only [st1] at h1; omega
    · intro w₁ w₂ hw₁ hw₂ hT₁ hT₂
      by_cases h1v : w₁ = v <;> by_cases h2v : w₂ = v
      · subst h1v; subst h2v
        rw [htin_v, Function.update_self]; dsimp only [st1] at hf_tm
        refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, by omega,
          ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ inst.rep.isTree.isAncestor_refl _ _⟩,
          fun h _ ↦ (h (inst.rep.isTree.isAncestor_refl _ _)).elim⟩
      · subst h1v
        have h2 := hf_in w₂ (hdesc_child w₂ hw₂ h2v) hT₂
        dsimp only [st1] at h2
        rw [htin_v, Function.update_self, Function.update_of_ne h2v]
        refine ⟨by omega, by omega, by omega, ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ hw₂⟩,
          fun h _ ↦ (h hw₂).elim⟩
      · subst w₂
        have h1 := hf_in w₁ (hdesc_child w₁ hw₁ h1v) hT₁
        dsimp only [st1] at h1
        have hna : ¬anc w₁ v := fun h ↦ h1v (inst.rep.isTree.isAncestor_antisymm h hw₁)
        rw [htin_v, Function.update_self, Function.update_of_ne h1v]
        refine ⟨by omega, by omega, by omega, ⟨fun h ↦ (hna h).elim, by omega⟩,
          fun _ h ↦ (h hw₁).elim⟩
      · rw [Function.update_of_ne h1v, Function.update_of_ne h2v]
        exact hf_pair w₁ w₂ (hdesc_child w₁ hw₁ h1v) (hdesc_child w₂ hw₂ h2v) hT₁ hT₂
    · intro w b hvw hvb hwT
      by_cases hwv : w = v <;> by_cases hbv : b = v
      · subst hwv; subst hbv
        rw [htin_v, hqPos_v, Function.update_self]; dsimp only [st1] at hf_tm
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ inst.rep.isTree.isAncestor_refl _ _⟩
      · subst hwv
        have h2 := hf_q b (hdesc_child b hvb hbv)
        dsimp only [st1] at h2
        rw [htin_v, Function.update_self]
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ hvb⟩
      · subst b
        have h1 := hf_in w (hdesc_child w hvw hwv) hwT
        dsimp only [st1] at h1
        have hna : ¬anc w v := fun h ↦ hwv (inst.rep.isTree.isAncestor_antisymm h hvw)
        rw [hqPos_v, Function.update_of_ne hwv]
        exact ⟨fun h ↦ (hna h).elim, by omega⟩
      · rw [Function.update_of_ne hwv]
        exact hf_anc w b (hdesc_child w hvw hwv) (hdesc_child b hvb hbv) hwT
  · have hTf : isT = false := Bool.eq_false_iff.mpr hT
    simp only [hTf, Bool.false_eq_true, ↓reduceIte]
    have ht1 : t1 = t0 := by simp [t1, hTf]
    have hqPos_v : st2.qPos v = t0 := by
      rw [hv_pres.2.2]; simp [st1, qPos1, ht1]
    have htm_end : st2.timer = t0 + 2 * inst.markedCount v := by
      simp only [hTf, Bool.false_eq_true, ↓reduceIte] at hmc_eq
      dsimp only [st1] at hf_tm
      omega
    refine ⟨htm_end, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hnw
      have hne : w ≠ v := fun h ↦ hnw (h ▸ inst.rep.isTree.isAncestor_refl inst.root v)
      have hnc : ∀ c ∈ inst.childrenList v, ¬anc c w := fun c hc hcw ↦
        hnw (inst.rep.isTree.isAncestor_trans
          ((inst.mem_childrenList_iff v c).mp hc).isAncestor hcw)
      have hp := hf_out w hnc
      refine ⟨?_, hp.2.1, ?_⟩
      · rw [hp.1]; simp [st1, tin1, hTf]
      · rw [hp.2.2]; simp [st1, qPos1, Function.update_of_ne hne]
    · intro w hvw hwT
      have hne : w ≠ v := fun h ↦ by subst h; exact hT hwT
      have h1 := hf_in w (hdesc_child w hvw hne) hwT
      dsimp only [st1] at h1; omega
    · intro b hvb
      by_cases hEq : b = v
      · subst hEq; rw [hqPos_v]; dsimp only [st1] at hf_tm; omega
      · have h1 := hf_q b (hdesc_child b hvb hEq)
        dsimp only [st1] at h1; omega
    · intro w₁ w₂ hw₁ hw₂ hT₁ hT₂
      have h1v : w₁ ≠ v := fun h ↦ by subst h; exact hT hT₁
      have h2v : w₂ ≠ v := fun h ↦ by subst h; exact hT hT₂
      exact hf_pair w₁ w₂ (hdesc_child w₁ hw₁ h1v) (hdesc_child w₂ hw₂ h2v) hT₁ hT₂
    · intro w b hvw hvb hwT
      have hwv : w ≠ v := fun h ↦ by subst h; exact hT hwT
      by_cases hbv : b = v
      · subst b
        have h1 := hf_in w (hdesc_child w hvw hwv) hwT
        dsimp only [st1] at h1
        have hna : ¬anc w v := fun h ↦ hwv (inst.rep.isTree.isAncestor_antisymm h hvw)
        rw [hqPos_v]
        exact ⟨fun h ↦ (hna h).elim, by omega⟩
      · exact hf_anc w b (hdesc_child w hvw hwv) (hdesc_child b hvb hbv) hwT

/-- The `CompressedEulerTour` obtained by running `eulerRec` from `inst.root` at timer `0`. -/
@[expose] noncomputable def toCompressedEulerTour (inst : BoundedLeafInstance) :
    CompressedEulerTour inst.T inst.root inst.rep.isTree inst.isTopBool :=
  let init : EulerState inst.m := ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let fin := inst.eulerRec inst.root init
  have hspec := inst.eulerRec_spec inst.root init
  have htm : fin.timer = 2 * inst.markedCount inst.root := by simpa [fin, init] using hspec.1
  { K := inst.markedCount inst.root
    tin := fin.tin
    tout := fin.tout
    qPos := fin.qPos
    tin_lt := fun u hu ↦ by
      have h := hspec.2.2.1 u (inst.rep.isTree.isAncestor_root inst.root u) hu
      dsimp only [fin] at htm ⊢; omega
    tout_lt := fun u hu ↦ by
      have h := hspec.2.2.1 u (inst.rep.isTree.isAncestor_root inst.root u) hu
      dsimp only [fin] at htm ⊢; omega
    tin_lt_tout := fun u hu ↦ (hspec.2.2.1 u (inst.rep.isTree.isAncestor_root inst.root u) hu).2.1
    tin_inj := fun u₁ u₂ h1 h2 ↦
      (hspec.2.2.2.2.1 u₁ u₂ (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) h1 h2).1
    tout_inj := fun u₁ u₂ h1 h2 ↦
      (hspec.2.2.2.2.1 u₁ u₂ (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) h1 h2).2.1
    tin_ne_tout := fun u₁ u₂ h1 h2 ↦
      (hspec.2.2.2.2.1 u₁ u₂ (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) h1 h2).2.2.1
    nested := fun u₁ u₂ h1 h2 ↦
      (hspec.2.2.2.2.1 u₁ u₂ (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) h1 h2).2.2.2.1
    disjoint_intervals := fun u₁ u₂ h1 h2 ↦
      (hspec.2.2.2.2.1 u₁ u₂ (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) h1 h2).2.2.2.2
    qPos_le := fun b ↦ by
      have h := (hspec.2.2.2.1 b (inst.rep.isTree.isAncestor_root _ _)).2
      dsimp only [fin] at htm ⊢; omega
    isAncestor_iff_qPos := fun u b hu ↦
      hspec.2.2.2.2.2 u b (inst.rep.isTree.isAncestor_root _ _)
        (inst.rep.isTree.isAncestor_root _ _) hu }

theorem eulerRec_attach_foldl (inst : BoundedLeafInstance) (l : List (Fin inst.m))
    (init : EulerState inst.m) :
    l.attach.foldl (fun acc x ↦ inst.eulerRec x.1 acc) init =
      l.foldl (fun acc x ↦ inst.eulerRec x acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
    exact ih _

theorem eulerRec_foldl_timer (inst : BoundedLeafInstance) (l : List (Fin inst.m))
    (init : EulerState inst.m) :
    (l.foldl (fun acc x ↦ inst.eulerRec x acc) init).timer =
      init.timer + 2 * (l.map inst.markedCount).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := (inst.eulerRec_spec a init).1
    have h2 := ih (inst.eulerRec a init)
    omega

theorem eulerRec_foldl_pres (inst : BoundedLeafInstance) (l : List (Fin inst.m))
    (w : Fin inst.m) (hna : ∀ c ∈ l, ¬inst.rep.isTree.IsAncestor inst.root c w)
    (init : EulerState inst.m) :
    let f := l.foldl (fun acc c ↦ inst.eulerRec c acc) init
    f.tin w = init.tin w ∧ f.tout w = init.tout w ∧ f.qPos w = init.qPos w := by
  induction l generalizing init with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hp1 := (inst.eulerRec_spec a init).2.1 w (hna a List.mem_cons_self)
    have hp2 := ih (fun c hc ↦ hna c (List.mem_cons_of_mem a hc)) (inst.eulerRec a init)
    exact ⟨hp2.1.trans hp1.1, hp2.2.1.trans hp1.2.1, hp2.2.2.trans hp1.2.2⟩

theorem not_anc_of_mem_childrenList (inst : BoundedLeafInstance) (v c : Fin inst.m)
    (hc : c ∈ inst.childrenList v) : ¬inst.rep.isTree.IsAncestor inst.root c v := by
  intro hcv
  have hvc := (inst.mem_childrenList_iff v c).mp hc
  have hEq := inst.rep.isTree.isAncestor_antisymm hvc.isAncestor hcv
  have hd := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hvc).2
  rw [← hEq] at hd; omega

theorem markedCount_decomp (inst : BoundedLeafInstance) (v : Fin inst.m) :
    inst.markedCount v =
      (if inst.isTopBool v then 1 else 0) + ((inst.childrenList v).map inst.markedCount).sum := by
  let init : EulerState inst.m := ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  have h1 := (inst.eulerRec_spec v init).1
  rw [BoundedLeafInstance.eulerRec] at h1
  rw [inst.eulerRec_attach_foldl] at h1
  have h2 := inst.eulerRec_foldl_timer (inst.childrenList v)
    ⟨if inst.isTopBool v then 1 else 0,
     if inst.isTopBool v then Function.update init.tin v 0 else init.tin,
     init.tout, Function.update init.qPos v (if inst.isTopBool v then 1 else 0)⟩
  by_cases hTv : inst.isTopBool v = true
  · simp only [hTv, ↓reduceIte] at h1 h2 ⊢
    dsimp only [init] at h1 h2
    rw [h2] at h1; omega
  · have hTf : inst.isTopBool v = false := Bool.eq_false_iff.mpr hTv
    simp only [hTf, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    dsimp only [init] at h1 h2
    rw [h2] at h1; omega

theorem toCompressedEulerTour_K (inst : BoundedLeafInstance) :
    inst.toCompressedEulerTour.K = inst.markedCount inst.root := rfl

theorem eulerRec_eq (inst : BoundedLeafInstance) (u : Fin inst.m) (st : EulerState inst.m) :
    inst.eulerRec u st =
      let t0 := st.timer
      let isT := inst.isTopBool u
      let t1 := if isT then t0 + 1 else t0
      let tin1 := if isT then Function.update st.tin u t0 else st.tin
      let qPos1 := Function.update st.qPos u t1
      let st1 : EulerState inst.m := ⟨t1, tin1, st.tout, qPos1⟩
      let st2 := (inst.childrenList u).foldl (fun acc c ↦ inst.eulerRec c acc) st1
      if isT then
        ⟨st2.timer + 1, st2.tin, Function.update st2.tout u st2.timer, st2.qPos⟩
      else
        st2 := by
  conv_lhs => rw [eulerRec]
  simp only [inst.eulerRec_attach_foldl]

end BoundedLeafInstance

/-! ## Generic `iterate` verification combinators -/

/-- Step-indexed invariant principle for `ValidHistory` of `iterate`. -/
theorem validHistory_iterate_stepInv {δ σ : Type} {w : ℕ}
    (Inv : ℕ → σ → Memory.State → Prop) (body : δ × σ → Memory.Prog σ) (d : δ)
    (n : ℕ) (a : σ) (s : Memory.State) (hinit : Inv n a s)
    (hstep : ∀ rem x t, Inv (rem + 1) x t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (d, x))) ∧
      Inv rem ((Memory.spec 0).clientResult t (body (d, x)))
        ((Memory.spec 0).clientState t (body (d, x)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate body d n a)) := by
  induction n generalizing a s with
  | zero => exact validHistory_pure _ _ _
  | succ rem ih =>
    obtain ⟨hv, hnext⟩ := hstep rem a s hinit
    exact validHistory_bind_step hv (ih _ _ hnext)

/-- Transport `iterationSafe` across parameter repacking produced by `realize`. -/
theorem iterationSafe_repack {δ₁ δ₂ σ : Type}
    (body : δ₂ × σ → Memory.Prog σ) (safe : ℕ → δ₂ × σ → Memory.State → Prop)
    (f : δ₁ → δ₂) {w : ℕ} {d₁ : δ₁} {n : ℕ} {x : σ} {s : Memory.State}
    (h : iterationSafe body safe w (f d₁) n x s) :
    iterationSafe (fun p : δ₁ × σ ↦ body (f p.1, p.2))
      (fun w' p s' ↦ safe w' (f p.1, p.2) s') w d₁ n x s := by
  induction n generalizing x s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih h.2⟩

theorem clientResult_iterate_add {δ σ : Type}
    (body : δ × σ → Memory.Prog σ) (d : δ) (a b : ℕ) (x : σ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (iterate body d (a + b) x) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (iterate body d a x))
        (iterate body d b ((Memory.spec 0).clientResult s (iterate body d a x))) := by
  induction a generalizing x s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change (Memory.spec 0).clientResult s (body (d, x) >>= iterate body d (a + b)) =
      (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (body (d, x) >>= iterate body d a))
        (iterate body d b
          ((Memory.spec 0).clientResult s (body (d, x) >>= iterate body d a)))
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_bind]
    exact ih _ _

theorem clientState_iterate_add {δ σ : Type}
    (body : δ × σ → Memory.Prog σ) (d : δ) (a b : ℕ) (x : σ) (s : Memory.State) :
    (Memory.spec 0).clientState s (iterate body d (a + b) x) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (iterate body d a x))
        (iterate body d b ((Memory.spec 0).clientResult s (iterate body d a x))) := by
  induction a generalizing x s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change (Memory.spec 0).clientState s (body (d, x) >>= iterate body d (a + b)) =
      (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (body (d, x) >>= iterate body d a))
        (iterate body d b
          ((Memory.spec 0).clientResult s (body (d, x) >>= iterate body d a)))
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_bind]
    exact ih _ _

theorem iterationSafe_add {δ σ : Type}
    (body : δ × σ → Memory.Prog σ) (safe : ℕ → δ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ) (a b : ℕ) (x : σ) (s : Memory.State)
    (ha : iterationSafe body safe w d a x s)
    (hb : iterationSafe body safe w d b
      ((Memory.spec 0).clientResult s (iterate body d a x))
      ((Memory.spec 0).clientState s (iterate body d a x))) :
    iterationSafe body safe w d (a + b) x s := by
  induction a generalizing x s with
  | zero => rw [Nat.zero_add]; exact hb
  | succ a ih =>
    rw [Nat.succ_add]
    obtain ⟨h1, hrest⟩ := ha
    change iterationSafe body safe w d b
      ((Memory.spec 0).clientResult s (body (d, x) >>= iterate body d a))
      ((Memory.spec 0).clientState s (body (d, x) >>= iterate body d a)) at hb
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind] at hb
    exact ⟨h1, ih _ _ hrest hb⟩

theorem validHistory_iterate_add {δ σ : Type}
    (body : δ × σ → Memory.Prog σ) (w : ℕ) (d : δ) (a b : ℕ) (x : σ) (s : Memory.State)
    (ha : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate body d a x)))
    (hb : (Memory.spec w).ValidHistory ((Memory.spec 0).clientState s (iterate body d a x))
      ((Memory.spec w).clientHistory ((Memory.spec 0).clientState s (iterate body d a x))
        (iterate body d b ((Memory.spec 0).clientResult s (iterate body d a x))))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate body d (a + b) x)) := by
  induction a generalizing x s with
  | zero => rw [Nat.zero_add]; exact hb
  | succ a ih =>
    rw [Nat.succ_add]
    change (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (body (d, x) >>= iterate body d a)) at ha
    obtain ⟨h1, hrest⟩ := (validHistory_bind' w (body (d, x)) (iterate body d a) s).mp ha
    change (Memory.spec w).ValidHistory
      ((Memory.spec 0).clientState s (body (d, x) >>= iterate body d a))
      ((Memory.spec w).clientHistory
        ((Memory.spec 0).clientState s (body (d, x) >>= iterate body d a))
        (iterate body d b
          ((Memory.spec 0).clientResult s (body (d, x) >>= iterate body d a)))) at hb
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind] at hb
    exact validHistory_bind_step h1 (ih _ _ hrest hb)

end Papers.arxiv_2406_03632

end
