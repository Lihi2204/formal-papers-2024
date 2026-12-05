module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.TreeBasics
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heavy-Light and Centroid Tree Decompositions (`main.tex`, Section 3.1)

This module formalizes Heavy-Light Decomposition (`main.tex`, lines 991–1048) and Tree Centroid
Decomposition (`main.tex`, lines 975–978), together with general path-product preservation on
`ParentClosed` subtrees.

## Main definitions & results

* `Papers.arxiv_2406_06321.treeProd_subTree_eq`: induced `ParentClosed` subtrees preserve
  `treeProd` for arbitrary vertex pairs `(u, v)`.
* `Papers.arxiv_2406_06321.IsHeavyChild`, `isHeavyChild_unique`, `heavyHead`, `heavyPathFinset`,
  `heavyPathVert`, `heavyPathIdx`, `heavyPath_treeProd_eq_rangeProd`, and `hldDecomp`:
  Heavy-Light Decomposition (`main.tex`, lines 991–1048).
* `Papers.arxiv_2406_06321.exists_tree_centroid`, `centroidNeighbor`, and
  `treeProd_centroid_split`: tree centroid decomposition (`main.tex`, lines 975–978) for 2-step
  `O(n log n)` general Tree Product queries.
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### General Path-Product Preservation on `ParentClosed` Subtrees -/

/-- Any vertex on the path from `rS` to `u ∈ S` belongs to a `ParentClosed` subset `S`. -/
theorem ParentClosed.mem_of_isAncestor_between {V : Type*} {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) {x u : V} (hu : u ∈ S)
    (hrx : hT.IsAncestor r rS x) (hxu : hT.IsAncestor r x u) : x ∈ S := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r u = m := ⟨T.vertexLength r u, rfl⟩
  induction m using Nat.strongRecOn generalizing u with
  | ind m ih =>
    by_cases hxu_eq : x = u
    · exact hxu_eq ▸ hu
    · have hur : u ≠ r := fun hr ↦ hxu_eq ((hT.isAncestor_root_iff).mp (hr ▸ hxu))
      have hu_ne_rS : u ≠ rS := by
        intro heq; subst heq
        exact hxu_eq (hT.isAncestor_antisymm hxu hrx)
      have hp_mem : hT.treeParent r u ∈ S := hS.parent_mem u hu hu_ne_rS
      have hxp : hT.IsAncestor r x (hT.treeParent r u) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hxu).resolve_left hxu_eq
      have hlt : T.vertexLength r (hT.treeParent r u) < m := by
        have := hT.vertexLength_treeParent_add_one hur; omega
      exact ih (T.vertexLength r (hT.treeParent r u)) hlt hp_mem hxp rfl

/-- `treeProd` on `subTree hA` agrees with `treeProd` on `T` for all pairs `(u, v)` in `A`. -/
theorem treeProd_subTree_eq {V S : Type*} [DecidableEq V] [Semigroup S]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {A : Finset V} {rA : V}
    (hA : ParentClosed hT r A rA) (val : V → S) (u v : {x // x ∈ A}) :
    treeProd (isTree_subTree hA) (fun x ↦ val x.1) u v = treeProd hT val u.1 v.1 := by
  by_cases huv : hT.IsAncestor r u.1 v.1
  · exact treeProd_subTree_anc hA val huv
  · by_cases hvu : hT.IsAncestor r v.1 u.1
    · have h1 := treeProd_mulOpposite (isTree_subTree hA) (fun x ↦ val x.1) v u
      have h2 := treeProd_mulOpposite hT val v.1 u.1
      have hanc := treeProd_subTree_anc hA (MulOpposite.op ∘ val) hvu
      exact MulOpposite.op_injective (h1.symm.trans (hanc.trans h2))
    · have huv' : ¬ (isTree_subTree hA).IsAncestor ⟨rA, hA.root_mem⟩ u v :=
        fun h ↦ huv ((isAncestor_subTree_iff hA).mp h)
      have hvu' : ¬ (isTree_subTree hA).IsAncestor ⟨rA, hA.root_mem⟩ v u :=
        fun h ↦ hvu ((isAncestor_subTree_iff hA).mp h)
      obtain ⟨w, hw_ch, hw_anc, hsplit⟩ :=
        treeProd_lca_split (isTree_subTree hA) (fun x ↦ val x.1) ⟨rA, hA.root_mem⟩ u v huv' hvu'
      let lSub := lca (isTree_subTree hA) ⟨rA, hA.root_mem⟩ u v
      have hl_mem : lca hT r u.1 v.1 ∈ A :=
        hA.mem_of_isAncestor_between u.2
          ((isAncestor_lca_iff hT r u.1 v.1 rA).mpr
            ⟨hA.root_isAncestor u.1 u.2, hA.root_isAncestor v.1 v.2⟩)
          (lca_isAncestor_left hT r u.1 v.1)
      have hl_eq : lSub.1 = lca hT r u.1 v.1 := by
        apply hT.isAncestor_antisymm
        · exact (isAncestor_lca_iff hT r u.1 v.1 lSub.1).mpr
            ⟨(isAncestor_subTree_iff hA).mp (lca_isAncestor_left (isTree_subTree hA) _ u v),
              (isAncestor_subTree_iff hA).mp (lca_isAncestor_right (isTree_subTree hA) _ u v)⟩
        · exact (isAncestor_subTree_iff hA).mp
            ((isAncestor_lca_iff (isTree_subTree hA) ⟨rA, hA.root_mem⟩ u v ⟨_, hl_mem⟩).mpr
              ⟨(isAncestor_subTree_iff hA).mpr (lca_isAncestor_left hT r u.1 v.1),
                (isAncestor_subTree_iff hA).mpr (lca_isAncestor_right hT r u.1 v.1)⟩)
      obtain ⟨wT, hwT_ch, hwT_anc, hsplitT⟩ := treeProd_lca_split hT val r u.1 v.1 huv hvu
      have hw_chT : hT.IsChild r (lca hT r u.1 v.1) w.1 :=
        hl_eq ▸ (isChild_subTree_iff hA).mp hw_ch
      have hw_ancT : hT.IsAncestor r w.1 v.1 := (isAncestor_subTree_iff hA).mp hw_anc
      have hw_eq : w.1 = wT := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne hw_chT hwT_ch hne) hw_ancT hwT_anc
      rw [hsplit, hsplitT]
      congr 1
      · have h1 := treeProd_mulOpposite (isTree_subTree hA) (fun x ↦ val x.1) lSub u
        have h2 := treeProd_mulOpposite hT val (lca hT r u.1 v.1) u.1
        have hanc := treeProd_subTree_anc hA (MulOpposite.op ∘ val)
          ((isAncestor_subTree_iff hA).mp
            (lca_isAncestor_left (isTree_subTree hA) ⟨rA, hA.root_mem⟩ u v))
        rw [hl_eq] at hanc
        exact MulOpposite.op_injective (h1.symm.trans (hanc.trans h2))
      · have hanc := treeProd_subTree_anc hA val hw_ancT
        rwa [hw_eq] at hanc

/-! ### Heavy-Light Decomposition (`main.tex`, lines 991–1048) -/

/-- Edge `(u, v)` (with `u` the parent of `v`) is *heavy* if `2 * SIZE(v) ≥ SIZE(u)`
(`main.tex`, lines 1000–1001). -/
def IsHeavyChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : Prop :=
  hT.IsChild r u v ∧ subtreeSize hT r u ≤ 2 * subtreeSize hT r v

/-- Every vertex has at most one heavy child (`main.tex`, lines 1001–1003). -/
theorem isHeavyChild_unique {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v₁ v₂ : V}
    (h₁ : IsHeavyChild hT r u v₁) (h₂ : IsHeavyChild hT r u v₂) : v₁ = v₂ := by
  classical
  by_contra hne
  have hm₁ : v₁ ∈ childrenFin hT r u := (mem_childrenFin_iff hT).mpr h₁.1
  have hm₂ : v₂ ∈ childrenFin hT r u := (mem_childrenFin_iff hT).mpr h₂.1
  have hsub : ({v₁, v₂} : Finset V) ⊆ childrenFin hT r u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : subtreeSize hT r v₁ + subtreeSize hT r v₂ ≤
      ∑ c ∈ childrenFin hT r u, subtreeSize hT r c := by
    have h1 := Finset.sum_le_sum_of_subset (f := subtreeSize hT r) hsub
    rwa [Finset.sum_pair hne] at h1
  have hrec := subtreeSize_eq_one_add_sum_children hT r u
  have hsz₁ := h₁.2
  have hsz₂ := h₂.2
  omega

/-- Along any light child edge `(u, v)`, the subtree size more than halves:
`2 * SIZE(v) < SIZE(u)` (`main.tex`, line 1001). -/
theorem two_mul_subtreeSize_lt_of_light {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (hc : hT.IsChild r u v) (hl : ¬ IsHeavyChild hT r u v) :
    2 * subtreeSize hT r v < subtreeSize hT r u := by
  have hnot : ¬ subtreeSize hT r u ≤ 2 * subtreeSize hT r v := fun h ↦ hl ⟨hc, h⟩
  omega

/-- The head of the heavy path containing `v` (`main.tex`, lines 1007–1008): the closest vertex
to `r` reachable from `v` by following heavy edges upward. -/
noncomputable def heavyHead {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (v : V) : V :=
  WellFounded.fix (C := fun m ↦ ∀ w : V, T.vertexLength r w = m → V) Nat.lt_wfRel.wf
    (fun m rec w hm ↦ by
      classical
      exact if h : w ≠ r ∧ IsHeavyChild hT r (hT.treeParent r w) w then
        rec (T.vertexLength r (hT.treeParent r w))
          (show T.vertexLength r (hT.treeParent r w) < m by
            have := hT.vertexLength_treeParent_add_one h.1; omega)
          (hT.treeParent r w) rfl
      else w)
    (T.vertexLength r v) v rfl

/-- Unfolding equation for `heavyHead`. -/
theorem heavyHead_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    heavyHead hT r v =
      (by classical
          exact if v ≠ r ∧ IsHeavyChild hT r (hT.treeParent r v) v then
            heavyHead hT r (hT.treeParent r v)
          else v) := by
  classical
  unfold heavyHead
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

/-- `heavyHead hT r r = r`. -/
@[simp]
theorem heavyHead_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : heavyHead hT r r = r := by
  rw [heavyHead_eq]
  split_ifs with h
  · exact (h.1 rfl).elim
  · rfl

/-- A heavy child shares its parent's `heavyHead`. -/
theorem heavyHead_of_isHeavyChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (h : IsHeavyChild hT r u v) :
    heavyHead hT r v = heavyHead hT r u := by
  have hvr : v ≠ r := h.1.ne_root
  have htp : hT.treeParent r v = u := hT.isAncestor_treeParent_of_isChild h.1
  rw [heavyHead_eq]
  split_ifs with hcond
  · rw [htp]
  · exact (hcond ⟨hvr, htp.symm ▸ h⟩).elim

/-- If `v = r` or the incoming edge `(treeParent r v, v)` is light, `heavyHead hT r v = v`. -/
theorem heavyHead_of_not_isHeavyChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} (h : v = r ∨ ¬ IsHeavyChild hT r (hT.treeParent r v) v) :
    heavyHead hT r v = v := by
  rw [heavyHead_eq]
  split_ifs with hcond
  · rcases h with rfl | hnot
    · exact (hcond.1 rfl).elim
    · exact (hnot hcond.2).elim
  · rfl

/-- `heavyHead hT r v` is an ancestor of `v`. -/
theorem heavyHead_isAncestor {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : hT.IsAncestor r (heavyHead hT r v) v := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    rw [heavyHead_eq]
    split_ifs with hcond
    · have hlt : T.vertexLength r (hT.treeParent r v) < m := by
        have := hT.vertexLength_treeParent_add_one hcond.1; omega
      exact hT.isAncestor_trans (ih _ hlt (hT.treeParent r v) rfl)
        (hT.treeParent_isAncestor hcond.1)
    · exact hT.isAncestor_refl r v

/-- `heavyHead` is idempotent: `heavyHead hT r (heavyHead hT r v) = heavyHead hT r v`. -/
@[simp]
theorem heavyHead_idem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : heavyHead hT r (heavyHead hT r v) = heavyHead hT r v := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases hcond : v ≠ r ∧ IsHeavyChild hT r (hT.treeParent r v) v
    · have heq : heavyHead hT r v = heavyHead hT r (hT.treeParent r v) :=
        heavyHead_of_isHeavyChild hT hcond.2
      rw [heq]
      have hlt : T.vertexLength r (hT.treeParent r v) < m := by
        have := hT.vertexLength_treeParent_add_one hcond.1; omega
      exact ih _ hlt (hT.treeParent r v) rfl
    · have heq : heavyHead hT r v = v := by
        rw [heavyHead_eq]; split_ifs; rfl
      rw [heq, heq]

/-- If `heavyHead hT r v = v` and `v ≠ r`, then `(treeParent r v, v)` is a light edge. -/
theorem not_isHeavyChild_of_heavyHead_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} (hv : heavyHead hT r v = v) (hvr : v ≠ r) :
    ¬ IsHeavyChild hT r (hT.treeParent r v) v := by
  intro hh
  have heq : heavyHead hT r v = heavyHead hT r (hT.treeParent r v) :=
    heavyHead_of_isHeavyChild hT hh
  rw [hv] at heq
  have hanc := heavyHead_isAncestor hT r (hT.treeParent r v)
  rw [← heq] at hanc
  have hlt : T.vertexLength r (hT.treeParent r v) < T.vertexLength r v := by
    have := hT.vertexLength_treeParent_add_one hvr; omega
  have hle := hT.vertexLength_le_of_isAncestor hanc
  omega

/-- Every vertex between `u` and `v` in the same heavy path belongs to that heavy path. -/
theorem heavyHead_eq_of_between {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u w v : V} (huw : hT.IsAncestor r u w) (hwv : hT.IsAncestor r w v)
    (huv : heavyHead hT r u = heavyHead hT r v) :
    heavyHead hT r w = heavyHead hT r v := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases hwv_eq : w = v
    · exact hwv_eq ▸ rfl
    · have hvr : v ≠ r := fun hr ↦ hwv_eq ((hT.isAncestor_root_iff).mp (hr ▸ hwv))
      have hne_head : heavyHead hT r v ≠ v := by
        intro hhv
        have hu_anc_v : hT.IsAncestor r u v := hT.isAncestor_trans huw hwv
        have hv_anc_u : hT.IsAncestor r v u := by
          rw [← hhv, ← huv]; exact heavyHead_isAncestor hT r u
        have huv_eq : u = v := hT.isAncestor_antisymm hu_anc_v hv_anc_u
        exact hwv_eq (hT.isAncestor_antisymm hwv (huv_eq ▸ huw))
      have hheavy : IsHeavyChild hT r (hT.treeParent r v) v := by
        by_contra hnot
        exact hne_head (heavyHead_of_not_isHeavyChild hT (Or.inr hnot))
      have hhead_p : heavyHead hT r v = heavyHead hT r (hT.treeParent r v) :=
        heavyHead_of_isHeavyChild hT hheavy
      have hwp : hT.IsAncestor r w (hT.treeParent r v) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hwv).resolve_left hwv_eq
      have hlt : T.vertexLength r (hT.treeParent r v) < m := by
        have := hT.vertexLength_treeParent_add_one hvr; omega
      rw [hhead_p]
      exact ih _ hlt hwp (huv.trans hhead_p) rfl

/-- Two vertices on the same heavy path at the same depth from `r` are equal. -/
theorem heavyPath_unique_at_depth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V}
    (hh : heavyHead hT r u = heavyHead hT r v)
    (hd : T.vertexLength r u = T.vertexLength r v) : u = v := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r u = m := ⟨T.vertexLength r u, rfl⟩
  induction m using Nat.strongRecOn generalizing u v with
  | ind m ih =>
    by_cases hu : heavyHead hT r u = u
    · have hv_anc : hT.IsAncestor r u v := by
        rw [← hu, hh]; exact heavyHead_isAncestor hT r v
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hv_anc hne
      omega
    · have hv : heavyHead hT r v ≠ v := by
        intro hveq
        have hu_anc : hT.IsAncestor r v u := by
          rw [← hveq, ← hh]; exact heavyHead_isAncestor hT r u
        have hne : v ≠ u := fun h ↦ hu (h ▸ hh.trans hveq)
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hu_anc hne
        omega
      have hur : u ≠ r := fun hr ↦ hu (hr ▸ heavyHead_root hT r)
      have hvr : v ≠ r := fun hr ↦ hv (hr ▸ heavyHead_root hT r)
      have hhu : IsHeavyChild hT r (hT.treeParent r u) u := by
        by_contra hnot; exact hu (heavyHead_of_not_isHeavyChild hT (Or.inr hnot))
      have hhv : IsHeavyChild hT r (hT.treeParent r v) v := by
        by_contra hnot; exact hv (heavyHead_of_not_isHeavyChild hT (Or.inr hnot))
      have hhp : heavyHead hT r (hT.treeParent r u) = heavyHead hT r (hT.treeParent r v) := by
        rw [← heavyHead_of_isHeavyChild hT hhu, ← heavyHead_of_isHeavyChild hT hhv, hh]
      have hlu := hT.vertexLength_treeParent_add_one hur
      have hlv := hT.vertexLength_treeParent_add_one hvr
      have hpar_eq : hT.treeParent r u = hT.treeParent r v :=
        ih (T.vertexLength r (hT.treeParent r u)) (by omega) hhp (by omega) rfl
      rw [hpar_eq] at hhu
      exact isHeavyChild_unique hT hhu hhv

/-- The finite set of vertices on the heavy path with head `h`. -/
noncomputable def heavyPathFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ heavyHead hT r v = h

@[simp]
theorem mem_heavyPathFinset_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r h v : V} :
    v ∈ heavyPathFinset hT r h ↔ heavyHead hT r v = h := by
  classical
  simp [heavyPathFinset]

/-- Depth offset of a vertex `v` along its heavy path (`vertexLength v - vertexLength (head v)`). -/
noncomputable def heavyDepthOffset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : ℕ :=
  T.vertexLength r v - T.vertexLength r (heavyHead hT r v)

private theorem heavyPath_walk_offsets {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h u : V) (m : ℕ) (hhu : hT.IsAncestor r h u) (hu : heavyHead hT r u = h)
    (hlen : T.vertexLength r u = T.vertexLength r h + m) :
    ∀ j ≤ m, ∃ w ∈ heavyPathFinset hT r h, T.vertexLength r w = T.vertexLength r h + j := by
  induction m generalizing u with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨u, (mem_heavyPathFinset_iff hT).mpr hu, hlen⟩
  | succ m ih =>
    intro j hj
    by_cases hjm : j = m + 1
    · subst hjm; exact ⟨u, (mem_heavyPathFinset_iff hT).mpr hu, hlen⟩
    · have hu_ne_h : u ≠ h := by intro heq; subst heq; omega
      have hur : u ≠ r := fun hr ↦ hu_ne_h ((hT.isAncestor_root_iff).mp (hr ▸ hhu)).symm
      have hhp : hT.IsAncestor r h (hT.treeParent r u) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hhu).resolve_left hu_ne_h.symm
      have hhead_h : heavyHead hT r h = h := by rw [← hu, heavyHead_idem]
      have hhead_p : heavyHead hT r (hT.treeParent r u) = h := by
        have := heavyHead_eq_of_between hT hhp (hT.treeParent_isAncestor hur)
          (hhead_h.trans hu.symm)
        rwa [hu] at this
      have hlen_p : T.vertexLength r (hT.treeParent r u) = T.vertexLength r h + m := by
        have := hT.vertexLength_treeParent_add_one hur; omega
      exact ih (hT.treeParent r u) hhp hhead_p hlen_p j (by omega)

private theorem heavyPath_offset_lt_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h v : V) (hv : heavyHead hT r v = h) :
    heavyDepthOffset hT r v < (heavyPathFinset hT r h).card := by
  classical
  set d := heavyDepthOffset hT r v
  have hanc : hT.IsAncestor r h v := hv ▸ heavyHead_isAncestor hT r v
  have hle : T.vertexLength r h ≤ T.vertexLength r v := hT.vertexLength_le_of_isAncestor hanc
  have hd_eq : d = T.vertexLength r v - T.vertexLength r h := by
    unfold d heavyDepthOffset; rw [hv]
  have hstep : ∀ k ≤ d, ∃ w ∈ heavyPathFinset hT r h,
      T.vertexLength r w = T.vertexLength r h + k :=
    heavyPath_walk_offsets hT r h v d hanc hv (by omega)
  have hcard_le : (Finset.range (d + 1)).card ≤ (heavyPathFinset hT r h).card := by
    let f : ℕ → V := fun k ↦ if hk : k ≤ d then (hstep k hk).choose else h
    have hf_maps : ∀ k ∈ Finset.range (d + 1), f k ∈ heavyPathFinset hT r h := by
      intro k hk
      have hkd : k ≤ d := by simp only [Finset.mem_range] at hk; omega
      simp only [f, hkd, ↓reduceDIte]
      exact (hstep k hkd).choose_spec.1
    have hf_inj : Set.InjOn f (Finset.range (d + 1) : Set ℕ) := by
      intro a ha b hb heq
      have ha' : a ≤ d := by simp only [Finset.mem_coe, Finset.mem_range] at ha; omega
      have hb' : b ≤ d := by simp only [Finset.mem_coe, Finset.mem_range] at hb; omega
      simp only [f, ha', hb', ↓reduceDIte] at heq
      have h1 := (hstep a ha').choose_spec.2
      have h2 := (hstep b hb').choose_spec.2
      rw [heq] at h1
      omega
    exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  simp only [Finset.card_range] at hcard_le
  omega

/-- Index of `v` inside the linear chain `Fin (heavyPathFinset hT r h).card`. -/
noncomputable def heavyPathIdx {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h v : V) (hv : heavyHead hT r v = h) :
    Fin (heavyPathFinset hT r h).card :=
  ⟨heavyDepthOffset hT r v, heavyPath_offset_lt_card hT r h v hv⟩

private theorem heavyPath_exists_at_offset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) (i : Fin (heavyPathFinset hT r h).card) :
    ∃ v ∈ heavyPathFinset hT r h, heavyDepthOffset hT r v = i.1 := by
  classical
  have hne : (heavyPathFinset hT r h).Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt i.2)
  obtain ⟨v_max, hv_max_mem, hv_max⟩ :=
    Finset.exists_max_image (heavyPathFinset hT r h) (heavyDepthOffset hT r) hne
  have hcard_le : (heavyPathFinset hT r h).card ≤ heavyDepthOffset hT r v_max + 1 := by
    have hf_maps : ∀ w ∈ heavyPathFinset hT r h,
        heavyDepthOffset hT r w ∈ Finset.range (heavyDepthOffset hT r v_max + 1) := by
      intro w hw
      rw [Finset.mem_range]
      have := hv_max w hw
      omega
    have hf_inj : Set.InjOn (heavyDepthOffset hT r) (heavyPathFinset hT r h : Set V) := by
      intro a ha b hb heq
      have ha' := (mem_heavyPathFinset_iff hT).mp ha
      have hb' := (mem_heavyPathFinset_iff hT).mp hb
      have hle_a := hT.vertexLength_le_of_isAncestor (ha' ▸ heavyHead_isAncestor hT r a)
      have hle_b := hT.vertexLength_le_of_isAncestor (hb' ▸ heavyHead_isAncestor hT r b)
      unfold heavyDepthOffset at heq
      rw [ha', hb'] at heq
      exact heavyPath_unique_at_depth hT (ha'.trans hb'.symm) (by omega)
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hf_maps hf_inj
  have hi_le : i.1 ≤ heavyDepthOffset hT r v_max := by omega
  have hv_max_h : heavyHead hT r v_max = h := (mem_heavyPathFinset_iff hT).mp hv_max_mem
  have hanc : hT.IsAncestor r h v_max := hv_max_h ▸ heavyHead_isAncestor hT r v_max
  have hle_len : T.vertexLength r h ≤ T.vertexLength r v_max :=
    hT.vertexLength_le_of_isAncestor hanc
  obtain ⟨w, hw_mem, hw_len⟩ := heavyPath_walk_offsets hT r h v_max
    (heavyDepthOffset hT r v_max) hanc hv_max_h
    (by unfold heavyDepthOffset; rw [hv_max_h]; omega) i.1 hi_le
  refine ⟨w, hw_mem, ?_⟩
  have hw_h : heavyHead hT r w = h := (mem_heavyPathFinset_iff hT).mp hw_mem
  unfold heavyDepthOffset
  rw [hw_h, hw_len]
  omega

/-- The `i`-th vertex along the heavy path with head `h` (ordered from `h` downward). -/
noncomputable def heavyPathVert {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) (i : Fin (heavyPathFinset hT r h).card) : V :=
  (heavyPath_exists_at_offset hT r h i).choose

/-- `heavyPathVert` stays inside the heavy path of `h`. -/
theorem heavyHead_heavyPathVert {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) (i : Fin (heavyPathFinset hT r h).card) :
    heavyHead hT r (heavyPathVert hT r h i) = h :=
  (mem_heavyPathFinset_iff hT).mp (heavyPath_exists_at_offset hT r h i).choose_spec.1

/-- `heavyDepthOffset` of `heavyPathVert hT r h i` equals `i.1`. -/
theorem heavyDepthOffset_heavyPathVert {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) (i : Fin (heavyPathFinset hT r h).card) :
    heavyDepthOffset hT r (heavyPathVert hT r h i) = i.1 :=
  (heavyPath_exists_at_offset hT r h i).choose_spec.2

/-- `heavyPathVert` is the inverse of `heavyPathIdx`. -/
theorem heavyPathVert_heavyPathIdx {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h v : V) (hv : heavyHead hT r v = h) :
    heavyPathVert hT r h (heavyPathIdx hT r h v hv) = v := by
  set w := heavyPathVert hT r h (heavyPathIdx hT r h v hv)
  have h1 : heavyHead hT r w = h := heavyHead_heavyPathVert hT r h (heavyPathIdx hT r h v hv)
  have h2 : heavyDepthOffset hT r w = heavyDepthOffset hT r v :=
    heavyDepthOffset_heavyPathVert hT r h (heavyPathIdx hT r h v hv)
  have hle1 := hT.vertexLength_le_of_isAncestor (h1 ▸ heavyHead_isAncestor hT r w)
  have hle2 := hT.vertexLength_le_of_isAncestor (hv ▸ heavyHead_isAncestor hT r v)
  unfold heavyDepthOffset at h2
  rw [h1, hv] at h2
  exact heavyPath_unique_at_depth hT (h1.trans hv.symm) (by omega)

/-- Consecutive vertices along `heavyPathVert` form parent-child edges in `T`. -/
theorem heavyPathVert_isChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r h : V) (i : ℕ) (hi : i + 1 < (heavyPathFinset hT r h).card) :
    hT.IsChild r (heavyPathVert hT r h ⟨i, by omega⟩) (heavyPathVert hT r h ⟨i + 1, hi⟩) := by
  set u := heavyPathVert hT r h ⟨i, by omega⟩
  set v := heavyPathVert hT r h ⟨i + 1, hi⟩
  have hu_h : heavyHead hT r u = h := heavyHead_heavyPathVert hT r h ⟨i, by omega⟩
  have hv_h : heavyHead hT r v = h := heavyHead_heavyPathVert hT r h ⟨i + 1, hi⟩
  have hu_d : heavyDepthOffset hT r u = i := heavyDepthOffset_heavyPathVert hT r h ⟨i, by omega⟩
  have hv_d : heavyDepthOffset hT r v = i + 1 := heavyDepthOffset_heavyPathVert hT r h ⟨i + 1, hi⟩
  have hhv : hT.IsAncestor r h v := hv_h ▸ heavyHead_isAncestor hT r v
  have hle_u := hT.vertexLength_le_of_isAncestor (hu_h ▸ heavyHead_isAncestor hT r u)
  have hle_v := hT.vertexLength_le_of_isAncestor hhv
  unfold heavyDepthOffset at hu_d hv_d
  rw [hu_h] at hu_d
  rw [hv_h] at hv_d
  have hv_ne_h : v ≠ h := by intro heq; rw [heq] at hv_d; omega
  have hvr : v ≠ r := by
    intro hr
    have h1 := hhv
    rw [hr] at h1
    exact hv_ne_h (hr.trans ((hT.isAncestor_root_iff).mp h1).symm)
  have hhead_h : heavyHead hT r h = h := by rw [← hv_h, heavyHead_idem]
  have hhp : hT.IsAncestor r h (hT.treeParent r v) :=
    ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hhv).resolve_left hv_ne_h.symm
  have hhead_p : heavyHead hT r (hT.treeParent r v) = h := by
    have := heavyHead_eq_of_between hT hhp (hT.treeParent_isAncestor hvr) (hhead_h.trans hv_h.symm)
    rwa [hv_h] at this
  have hlen_p : T.vertexLength r (hT.treeParent r v) = T.vertexLength r u := by
    have := hT.vertexLength_treeParent_add_one hvr; omega
  have hpu : hT.treeParent r v = u :=
    heavyPath_unique_at_depth hT (hhead_p.trans hu_h.symm) hlen_p
  rw [← hpu]
  exact hT.isChild_treeParent hvr

/-- Any two vertices along `heavyPathVert` with `i ≤ j` are ancestor-descendant and have
`treeProd` equal to the linear `rangeProd` along `heavyPathVert` (`main.tex`, lines 1022–1035). -/
theorem heavyPath_treeProd_eq_rangeProd {V S : Type*} [Fintype V] [Semigroup S]
    {T : SimpleGraph V} (hT : T.IsTree) (r h : V) (val : V → S)
    {i j : Fin (heavyPathFinset hT r h).card} (hij : i ≤ j) :
    hT.IsAncestor r (heavyPathVert hT r h i) (heavyPathVert hT r h j) ∧
      treeProd hT val (heavyPathVert hT r h i) (heavyPathVert hT r h j) =
        rangeProd (fun t ↦ val (heavyPathVert hT r h t)) i j hij := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  have hab : a ≤ b := hij
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd
  induction d with
  | zero =>
    refine ⟨hT.isAncestor_refl r _, ?_⟩
    change treeProd hT val (heavyPathVert hT r h ⟨a, ha⟩) (heavyPathVert hT r h ⟨a, ha⟩) =
      rangeProd (fun t ↦ val (heavyPathVert hT r h t)) ⟨a, ha⟩ ⟨a, ha⟩ le_rfl
    rw [treeProd_self, rangeProd_self]
  | succ d ih =>
    have hb' : a + d < (heavyPathFinset hT r h).card := by omega
    have hle' : (⟨a, ha⟩ : Fin _) ≤ ⟨a + d, hb'⟩ := by change a ≤ a + d; omega
    obtain ⟨hanc', hprod'⟩ := ih hb' hle' (by omega)
    have hch : hT.IsChild r (heavyPathVert hT r h ⟨a + d, hb'⟩)
        (heavyPathVert hT r h ⟨a + (d + 1), hb⟩) := by
      have heq : (⟨a + (d + 1), hb⟩ : Fin _) = ⟨a + d + 1, by omega⟩ :=
        Fin.ext (show a + (d + 1) = a + d + 1 by omega)
      rw [heq]
      exact heavyPathVert_isChild hT r h (a + d) (by omega)
    refine ⟨hT.isAncestor_trans hanc' hch.isAncestor, ?_⟩
    rw [treeProd_anc_split_child hT val hanc' hch (hT.isAncestor_refl r _),
      hprod', treeProd_self]
    exact rangeProd_succ_right (fun t ↦ val (heavyPathVert hT r h t)) hle' hb

/-- `heavyPathIdx` preserves ancestor order along a heavy path. -/
theorem heavyPathIdx_le_of_isAncestor {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r h u v : V} (hu : heavyHead hT r u = h) (hv : heavyHead hT r v = h)
    (huv : hT.IsAncestor r u v) :
    heavyPathIdx hT r h u hu ≤ heavyPathIdx hT r h v hv := by
  change heavyDepthOffset hT r u ≤ heavyDepthOffset hT r v
  unfold heavyDepthOffset
  rw [hu, hv]
  exact Nat.sub_le_sub_right (hT.vertexLength_le_of_isAncestor huv) _

/-- Heavy-Light Decomposition path-splitting theorem (`main.tex`, lines 1010–1018 & 1037–1048):
every ancestor-descendant path `(u, v)` splits into a first heavy sub-path `(u, firstEnd)` inside
`u`'s heavy path followed by at most `Nat.log 2 |V|` full heavy-head prefix sub-paths
`(heavyHead w, w)` (stated in `FreeSemigroup V`, hence universal for all semigroups). -/
theorem hldDecomp {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) (huv : hT.IsAncestor r u v) :
    ∃ (firstEnd : V) (tail : List V),
      heavyHead hT r firstEnd = heavyHead hT r u ∧
      hT.IsAncestor r u firstEnd ∧
      tail.length ≤ Nat.log 2 (Fintype.card V) ∧
      treeProd hT FreeSemigroup.of u v =
        listProd
          (treeProd hT FreeSemigroup.of u firstEnd ::
            tail.map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w)
          (by simp) := by
  have hmain : ∀ (m : ℕ) {v : V}, hT.IsAncestor r u v → T.vertexLength r v = m →
      ∃ (firstEnd : V) (tail : List V),
        heavyHead hT r firstEnd = heavyHead hT r u ∧
        hT.IsAncestor r u firstEnd ∧
        2 ^ tail.length * subtreeSize hT r v ≤ subtreeSize hT r u ∧
        treeProd hT FreeSemigroup.of u v =
          listProd
            (treeProd hT FreeSemigroup.of u firstEnd ::
              tail.map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w)
            (by simp) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v huv hm
      by_cases hsame : heavyHead hT r u = heavyHead hT r v
      · refine ⟨v, [], hsame.symm, huv, ?_, ?_⟩
        · simp only [List.length_nil, pow_zero, one_mul]
          rw [subtreeSize_eq_card, subtreeSize_eq_card]
          exact Finset.card_le_card fun x hx ↦ (mem_subtreeFinset_iff hT).mpr
            (hT.isAncestor_trans huv ((mem_subtreeFinset_iff hT).mp hx))
        · simp
      · set h := heavyHead hT r v
        have hhv_anc : hT.IsAncestor r h v := heavyHead_isAncestor hT r v
        have hu_ne_h : u ≠ h := by
          intro heq
          apply hsame
          rw [heq]
          exact heavyHead_idem hT r v
        have huh : hT.IsAncestor r u h := by
          rcases isAncestor_or_isAncestor_of_isAncestor hT huv hhv_anc with h1 | h1
          · exact h1
          · exfalso
            exact hsame (heavyHead_eq_of_between hT h1 huv (heavyHead_idem hT r v))
        have hhr : h ≠ r := fun hr ↦ hu_ne_h ((hT.isAncestor_root_iff).mp (hr ▸ huh))
        set p := hT.treeParent r h
        have hup : hT.IsAncestor r u p :=
          ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hhr).mp huh).resolve_left hu_ne_h
        have hch : hT.IsChild r p h := hT.isChild_treeParent hhr
        have hlight : ¬ IsHeavyChild hT r p h :=
          not_isHeavyChild_of_heavyHead_eq hT (heavyHead_idem hT r v) hhr
        have hhalf : 2 * subtreeSize hT r h < subtreeSize hT r p :=
          two_mul_subtreeSize_lt_of_light hT hch hlight
        have hv_le_h : subtreeSize hT r v ≤ subtreeSize hT r h := by
          rw [subtreeSize_eq_card, subtreeSize_eq_card]
          exact Finset.card_le_card fun x hx ↦ (mem_subtreeFinset_iff hT).mpr
            (hT.isAncestor_trans hhv_anc ((mem_subtreeFinset_iff hT).mp hx))
        have hlt : T.vertexLength r p < m := by
          have h1 := hT.vertexLength_le_of_isAncestor hhv_anc
          have h2 := hT.vertexLength_treeParent_add_one hhr
          change T.vertexLength r p + 1 = T.vertexLength r h at h2
          omega
        obtain ⟨fe, tl, hfe_h, hfe_anc, hpow, hprod⟩ := ih (T.vertexLength r p) hlt hup rfl
        refine ⟨fe, tl ++ [v], hfe_h, hfe_anc, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, pow_succ]
          calc 2 ^ tl.length * 2 * subtreeSize hT r v
              = 2 ^ tl.length * (2 * subtreeSize hT r v) := by ring
            _ ≤ 2 ^ tl.length * subtreeSize hT r p :=
                Nat.mul_le_mul_left _ (by omega)
            _ ≤ subtreeSize hT r u := hpow
        · rw [treeProd_anc_split_child hT FreeSemigroup.of hup hch hhv_anc, hprod]
          have hmap : (treeProd hT FreeSemigroup.of u fe ::
              (tl ++ [v]).map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w) =
              (treeProd hT FreeSemigroup.of u fe ::
                tl.map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w) ++
              [treeProd hT FreeSemigroup.of h v] := by
            simp [h]
          rw [listProd_congr hmap (by simp) (by simp),
            listProd_append (by simp) (by simp)]
          rfl
  obtain ⟨fe, tl, hfe_h, hfe_anc, hpow, hprod⟩ := hmain (T.vertexLength r v) huv rfl
  refine ⟨fe, tl, hfe_h, hfe_anc, ?_, hprod⟩
  have hpos_v : 1 ≤ subtreeSize hT r v := one_le_subtreeSize hT r v
  have hle_N : subtreeSize hT r u ≤ Fintype.card V := subtreeSize_le_card hT r u
  have h2le : 2 ^ tl.length ≤ Fintype.card V := by
    calc 2 ^ tl.length = 2 ^ tl.length * 1 := (mul_one _).symm
      _ ≤ 2 ^ tl.length * subtreeSize hT r v := Nat.mul_le_mul_left _ hpos_v
      _ ≤ subtreeSize hT r u := hpow
      _ ≤ Fintype.card V := hle_N
  exact Nat.le_log_of_pow_le (by decide) h2le

/-! ### Tree Centroid Decomposition (`main.tex`, lines 975–978) -/

/-- Existence of a centroid vertex `c` in any finite rooted tree `(T, r)`: every child subtree of
`c` and the complement outside `c`'s subtree each have size at most `|V| / 2`. -/
theorem exists_tree_centroid {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∃ c : V,
      (∀ w : V, hT.IsChild r c w → 2 * subtreeSize hT r w ≤ Fintype.card V) ∧
      2 * (Fintype.card V - subtreeSize hT r c) ≤ Fintype.card V := by
  classical
  set N := Fintype.card V
  have hNpos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨r⟩
  let heavy : Finset V := Finset.univ.filter fun x ↦ N < 2 * subtreeSize hT r x
  have hne : heavy.Nonempty := by
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
    rw [subtreeSize_root hT r]; omega
  obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image heavy (subtreeSize hT r) hne
  have hc_gt : N < 2 * subtreeSize hT r c := (Finset.mem_filter.mp hc_mem).2
  have hc_le : subtreeSize hT r c ≤ N := subtreeSize_le_card hT r c
  refine ⟨c, ?_, by omega⟩
  intro w hw
  by_contra hgt
  push Not at hgt
  have hw_mem : w ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩
  have hle := hc_min w hw_mem
  have hlt : subtreeSize hT r w < subtreeSize hT r c := by
    rw [subtreeSize_eq_one_add_sum_children hT r c]
    have hsingle := Finset.single_le_sum (f := subtreeSize hT r) (fun _ _ ↦ Nat.zero_le _)
      ((mem_childrenFin_iff hT).mpr hw)
    omega
  omega

/-- For a centroid `c` and `x ≠ c`, the unique neighbor of `c` lying on the path from `c` to `x`:
either the unique child `w` of `c` above `x` (when `c` is an ancestor of `x`), or `treeParent r c`
(when `x` lies outside `subtreeFinset hT r c`). -/
noncomputable def centroidNeighbor {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r c x : V) : V := by
  classical
  exact if h : hT.IsAncestor r c x ∧ x ≠ c then
    ((hT.mem_sector_ne_iff_existsUnique_child).mp h).choose
  else hT.treeParent r c

/-- For any `x ≠ c`, `centroidNeighbor hT r c x` is adjacent to `c` in `T`. -/
theorem centroidNeighbor_adj {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r c x : V) (hxc : x ≠ c) :
    T.Adj c (centroidNeighbor hT r c x) := by
  classical
  unfold centroidNeighbor
  split_ifs with h
  · exact ((hT.mem_sector_ne_iff_existsUnique_child).mp h).choose_spec.1.1.adj
  · have hcr : c ≠ r := by
      intro hr; subst hr; exact h ⟨hT.isAncestor_root c x, hxc⟩
    exact (hT.isChild_treeParent hcr).adj.symm

/-- Every `x` strictly in `subtreeFinset hT r w` (for child `w` of `c`) has
`centroidNeighbor hT r c x = w`. -/
theorem centroidNeighbor_of_child {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r c w x : V} (hw : hT.IsChild r c w) (hwx : hT.IsAncestor r w x) :
    centroidNeighbor hT r c x = w := by
  classical
  have hcx : hT.IsAncestor r c x := hT.isAncestor_trans hw.isAncestor hwx
  have hxc : x ≠ c := fun heq ↦ hT.notMem_sector_of_isChild hw (heq ▸ hwx)
  unfold centroidNeighbor
  split_ifs with h
  · exact ((hT.mem_sector_ne_iff_existsUnique_child).mp h).choose_spec.2 w ⟨hw, hwx⟩ |>.symm
  · exact (h ⟨hcx, hxc⟩).elim

/-- Every `x` outside `subtreeFinset hT r c` has `centroidNeighbor hT r c x = treeParent r c`. -/
theorem centroidNeighbor_of_not_anc {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r c x : V} (hnot : ¬ hT.IsAncestor r c x) :
    centroidNeighbor hT r c x = hT.treeParent r c := by
  classical
  unfold centroidNeighbor
  split_ifs with h
  · exact (hnot h.1).elim
  · rfl

private theorem mem_uniquePath_centroid_side {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r c x : V) (hxc : x ≠ c) :
    ∀ y ∈ (hT.uniquePath (centroidNeighbor hT r c x) x).support,
      y ≠ c ∧ centroidNeighbor hT r c y = centroidNeighbor hT r c x := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hcx : hT.IsAncestor r c x
  · set w := centroidNeighbor hT r c x
    have hw_spec : hT.IsChild r c w ∧ hT.IsAncestor r w x := by
      unfold w centroidNeighbor
      split_ifs with h
      · exact ((hT.mem_sector_ne_iff_existsUnique_child).mp h).choose_spec.1
      · exact (h ⟨hcx, hxc⟩).elim
    intro y hy
    have hwy : hT.IsAncestor r w y := ((mem_uniquePath_anc_iff hT hw_spec.2).mp hy).1
    exact ⟨fun heq ↦ hT.notMem_sector_of_isChild hw_spec.1 (heq ▸ hwy),
      centroidNeighbor_of_child hT hw_spec.1 hwy⟩
  · have hcr : c ≠ r := fun hr ↦ hcx (hr ▸ hT.isAncestor_root c x)
    have hcn : centroidNeighbor hT r c x = hT.treeParent r c :=
      centroidNeighbor_of_not_anc hT hcx
    rw [hcn]
    intro y hy
    have hy_not : ¬ hT.IsAncestor r c y := by
      intro hcy
      have hpc_not : ¬ hT.IsAncestor r c (hT.treeParent r c) := fun h ↦ by
        have h1 := hT.vertexLength_le_of_isAncestor h
        have h2 := hT.vertexLength_treeParent_add_one hcr
        omega
      let S : Finset V := Finset.univ \ subtreeFinset hT r c
      have hPC : ParentClosed hT r S r := parentClosed_sdiff_subtreeFinset hT hcr
      have hxS : x ∈ S := by simp [S, mem_subtreeFinset_iff, hcx]
      have hpS : hT.treeParent r c ∈ S := by simp [S, mem_subtreeFinset_iff, hpc_not]
      let pSub := (isTree_subTree hPC).uniquePath ⟨hT.treeParent r c, hpS⟩ ⟨x, hxS⟩
      let hom : subTree hPC →g T :=
        ⟨Subtype.val, fun {a b} hab ↦ by
          have hch : (isTree_subTree hPC).IsChild ⟨r, hPC.root_mem⟩ a b ∨
              (isTree_subTree hPC).IsChild ⟨r, hPC.root_mem⟩ b a := by
            by_cases hmem : b ∈ ((isTree_subTree hPC).uniquePath ⟨r, hPC.root_mem⟩ a).support
            · right; exact ((isTree_subTree hPC).isChild_def _ _ _).mpr ⟨hab.symm, hmem⟩
            · left
              have hcat :
                  (((isTree_subTree hPC).uniquePath ⟨r, hPC.root_mem⟩ a).concat hab).IsPath := by
                rw [SimpleGraph.Walk.isPath_concat]
                exact ⟨(isTree_subTree hPC).uniquePath_isPath _ _, hmem⟩
              have huniq := (isTree_subTree hPC).uniquePath_eq_of_isPath hcat
              refine ((isTree_subTree hPC).isChild_def _ _ _).mpr ⟨hab, ?_⟩
              rw [(isTree_subTree hPC).isAncestor_def, ← huniq,
                SimpleGraph.Walk.support_concat, List.mem_append]
              exact Or.inl (SimpleGraph.Walk.end_mem_support _)
          rcases hch with h | h
          · exact ((isChild_subTree_iff hPC).mp h).adj
          · exact ((isChild_subTree_iff hPC).mp h).adj.symm⟩
      have hmap_isPath : (pSub.map hom).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact ((isTree_subTree hPC).uniquePath_isPath _ _).support_nodup.map Subtype.val_injective
      have huniq : pSub.map hom = hT.uniquePath (hT.treeParent r c) x :=
        hT.uniquePath_eq_of_isPath hmap_isPath
      rw [← huniq, SimpleGraph.Walk.support_map, List.mem_map] at hy
      rcases hy with ⟨⟨z, hzS⟩, _, rfl⟩
      exact (Finset.mem_sdiff.mp hzS).2 ((mem_subtreeFinset_iff hT).mpr hcy)
    exact ⟨fun heq ↦ hy_not (heq ▸ hT.isAncestor_refl r c),
      centroidNeighbor_of_not_anc hT hy_not⟩

/-- Centroid path-product split (`main.tex`, lines 975–978):
1. From `c` to any `v ≠ c`: `treeProd c v = val c * treeProd (centroidNeighbor c v) v`.
2. Between any `u ≠ c, v ≠ c` in distinct components
   (`centroidNeighbor c u ≠ centroidNeighbor c v`):
   `treeProd u v = treeProd u c * treeProd (centroidNeighbor c v) v`. -/
theorem treeProd_centroid_split {V S : Type*} [Finite V] [Semigroup S]
    {T : SimpleGraph V} (hT : T.IsTree) (val : V → S) (r c : V) :
    (∀ v : V, v ≠ c →
      treeProd hT val c v = val c * treeProd hT val (centroidNeighbor hT r c v) v) ∧
    (∀ u v : V, u ≠ c → v ≠ c →
      centroidNeighbor hT r c u ≠ centroidNeighbor hT r c v →
      treeProd hT val u v =
        treeProd hT val u c * treeProd hT val (centroidNeighbor hT r c v) v) := by
  have h1 : ∀ v : V, v ≠ c →
      treeProd hT val c v = val c * treeProd hT val (centroidNeighbor hT r c v) v := by
    intro v hvc
    have hadj : T.Adj c (centroidNeighbor hT r c v) := centroidNeighbor_adj hT r c v hvc
    rw [← treeProd_self hT val c]
    apply treeProd_split_edge hT val hadj
    symm
    apply hT.uniquePath_eq_of_isPath
    rw [hT.uniquePath_self, SimpleGraph.Walk.nil_append, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hT.uniquePath_isPath _ _, fun hmem ↦ ?_⟩
    exact (mem_uniquePath_centroid_side hT r c v hvc c hmem).1 rfl
  refine ⟨h1, ?_⟩
  intro u v huc hvc hne
  have hadj_v : T.Adj c (centroidNeighbor hT r c v) := centroidNeighbor_adj hT r c v hvc
  apply treeProd_split_edge hT val hadj_v
  symm
  apply hT.uniquePath_eq_of_isPath
  have huc_supp : ∀ x ∈ (hT.uniquePath u c).support,
      x = c ∨ centroidNeighbor hT r c x = centroidNeighbor hT r c u := by
    intro x hx
    have hx' : x ∈ (hT.uniquePath c u).support := by
      rw [← hT.uniquePath_reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hx
    have hcu_eq : SimpleGraph.Walk.cons (centroidNeighbor_adj hT r c u huc)
        (hT.uniquePath (centroidNeighbor hT r c u) u) = hT.uniquePath c u := by
      apply hT.uniquePath_eq_of_isPath
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hT.uniquePath_isPath _ _, fun hmem ↦
        (mem_uniquePath_centroid_side hT r c u huc c hmem).1 rfl⟩
    rw [← hcu_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx'
    rcases hx' with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (mem_uniquePath_centroid_side hT r c u huc x hmem).2
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
  refine ⟨(hT.uniquePath_isPath u c).support_nodup,
    (hT.uniquePath_isPath (centroidNeighbor hT r c v) v).support_nodup, ?_⟩
  intro x hx₁ y hx₂ hxy
  subst hxy
  have hside := mem_uniquePath_centroid_side hT r c v hvc x hx₂
  rcases huc_supp x hx₁ with rfl | hsame
  · exact hside.1 rfl
  · exact hne (hsame.symm.trans hside.2)

end Papers.arxiv_2406_06321
