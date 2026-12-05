module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.DiscreteSpannerCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete 2-Additive Spanner Construction (`arXiv:2402.14604`, Section 6)

This module completes the formalization of Theorem `th:spanner_d1` (`main.tex:946-953`), proving
size, time, and metric bounds for `buildDiscreteSpannerM`, the genuine `TimeM ℕ` $2^{O(D)} n \log n$
construction of a $2$-additive spanner $S$ in $(\mathbb{B}^D, d_1)$ for any finite nonempty
$P \subset \mathbb{B}^D$.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Multi-orthant forest, bridge-enumeration, and orthant-tree builders -/

/-- Builds one compressed quadtree per active orthant root in `roots`. -/
noncomputable def buildForestAuxM {D : ℕ} (pts : List (DiscPoint D)) :
    List (DiscPoint D) → TimeM ℕ (List (CompressedQuadtree D))
  | [] => pure []
  | r :: rs => do
    let _ ← filterSubtreeM r pts
    let sub := (filterSubtreeM r pts).ret
    let rest ← buildForestAuxM pts rs
    if sub = [] then
      pure rest
    else
      let T ← buildCompressedQuadtreeM r sub (fun p hp => by
        change p ∈ (filterSubtreeM r pts).ret at hp
        rw [filterSubtreeM_ret, List.mem_filter] at hp
        exact of_decide_eq_true hp.2)
      pure (T :: rest)

/-- Case-1 bridges over a list of nodes `us` of `T₁`. -/
noncomputable def case1NodesM {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) :
    List (ZOrderKey D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | u :: us => do
    let e1 ← case1NeighborsM trees T₁ u.pt u.pt.horizNeighborFinset.toList
    let e2 ← case1NodesM trees T₁ us
    pure (e1 ++ e2)

/-- Case-1 bridges over all quadtrees in `trees`. -/
noncomputable def case1AllM {D : ℕ} (allTrees : List (CompressedQuadtree D)) :
    List (CompressedQuadtree D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | T₁ :: rest => do
    let e1 ← case1NodesM allTrees T₁ T₁.sortedNodes.toList
    let e2 ← case1AllM allTrees rest
    pure (e1 ++ e2)

/-- Case-2 bridges over all nodes `us` of `T₁`. -/
noncomputable def case2NodesM {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) :
    List (ZOrderKey D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | u :: us => do
    let rest ← case2NodesM trees T₁ us
    let cnt₁ ← countNonemptyChildrenPointsM T₁ u.pt
    if cnt₁ = 1 then
      let oc₁ ← succStrictInSortedM T₁.sortedNodes u
      match oc₁ with
      | none => pure rest
      | some c₁ =>
        let e1 ← case2NeighborsM trees T₁ c₁ u.pt.horizNeighborFinset.toList
        pure (e1 ++ rest)
    else pure rest

/-- Case-2 bridges over all quadtrees in `trees`. -/
noncomputable def case2AllM {D : ℕ} (allTrees : List (CompressedQuadtree D)) :
    List (CompressedQuadtree D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | T₁ :: rest => do
    let e1 ← case2NodesM allTrees T₁ T₁.sortedNodes.toList
    let e2 ← case2AllM allTrees rest
    pure (e1 ++ e2)

/-! ### Forest, Case-1, and Case-2 lemmas -/

private theorem orthantRoots_disjoint_ancestor {D : ℕ} {M : ℤ} {r₁ r₂ x : DiscPoint D}
    (h1 : r₁ ∈ orthantRoots D M) (h2 : r₂ ∈ orthantRoots D M)
    (ha1 : DiscPoint.IsAncestorOrEq r₁ x) (ha2 : DiscPoint.IsAncestorOrEq r₂ x) : r₁ = r₂ := by
  have he1 := (DiscPoint.isAncestorOrEq_iff.mp ha1).2
  have he2 := (DiscPoint.isAncestorOrEq_iff.mp ha2).2
  rw [orthantRoots_level h1] at he1
  rw [orthantRoots_level h2] at he2
  exact he1.symm.trans he2

private theorem buildForestAuxM_spec {D : ℕ} (P : Finset (DiscPoint D)) (M : ℤ)
    (rs : List (DiscPoint D)) (hrs_nd : rs.Nodup)
    (hrs_sub : ∀ r ∈ rs, r ∈ orthantRoots D M) :
    let trees := (buildForestAuxM P.toList rs).ret
    (∀ T ∈ trees, T.root ∈ rs ∧ T.root ∈ orthantRoots D M ∧
      T.points = P.filter (fun p => DiscPoint.IsAncestorOrEq T.root p) ∧ T.points.Nonempty) ∧
    (trees.map CompressedQuadtree.root).Nodup ∧
    (∀ r ∈ rs, (P.filter fun p => DiscPoint.IsAncestorOrEq r p).Nonempty →
      ∃ T ∈ trees, T.root = r) := by
  induction rs with
  | nil => simp [buildForestAuxM]
  | cons r rs ih =>
    simp only [buildForestAuxM, TimeM.ret_bind]
    have hrs_nd' := List.nodup_cons.mp hrs_nd
    obtain ⟨h1, hnd, hcov⟩ := ih hrs_nd'.2 (fun x hx => hrs_sub x (List.mem_cons_of_mem _ hx))
    have hsub_eq : (filterSubtreeM r P.toList).ret.toFinset =
        P.filter (fun p => DiscPoint.IsAncestorOrEq r p) := by
      ext p
      rw [filterSubtreeM_ret, List.mem_toFinset, List.mem_filter, Finset.mem_toList,
        decide_eq_true_eq, Finset.mem_filter]
    split_ifs with hempty
    · simp only [TimeM.ret_pure]
      refine ⟨fun T hT => ?_, hnd, fun r' hr' hne => ?_⟩
      · obtain ⟨hm, hor, hpts, hne⟩ := h1 T hT
        exact ⟨List.mem_cons_of_mem _ hm, hor, hpts, hne⟩
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exfalso
          obtain ⟨p, hp⟩ := hne
          rw [← hsub_eq, hempty] at hp
          exact List.not_mem_nil (List.mem_toFinset.mp hp)
        · exact hcov r' hr'' hne
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      set T₀ := (buildCompressedQuadtreeM r (filterSubtreeM r P.toList).ret _).ret
      have hT0_root : T₀.root = r := buildCompressedQuadtreeM_root _ _ _
      have hT0_pts : T₀.points = P.filter (fun p => DiscPoint.IsAncestorOrEq r p) := by
        rw [buildCompressedQuadtreeM_points, hsub_eq]
      have hT0_ne : T₀.points.Nonempty := by
        rw [buildCompressedQuadtreeM_points]
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hempty
        exact ⟨p, List.mem_toFinset.mpr hp⟩
      refine ⟨fun T hT => ?_, ?_, fun r' hr' hne => ?_⟩
      · rcases List.mem_cons.mp hT with rfl | hT'
        · rw [hT0_root]
          exact ⟨List.mem_cons_self .., hrs_sub r (List.mem_cons_self ..), hT0_pts, hT0_ne⟩
        · obtain ⟨hm, hor, hpts, hne⟩ := h1 T hT'
          exact ⟨List.mem_cons_of_mem _ hm, hor, hpts, hne⟩
      · rw [List.map_cons, List.nodup_cons, hT0_root]
        refine ⟨fun hm => ?_, hnd⟩
        rw [List.mem_map] at hm
        obtain ⟨T', hT', hT'r⟩ := hm
        exact hrs_nd'.1 (hT'r ▸ (h1 T' hT').1)
      · rcases List.mem_cons.mp hr' with rfl | hr''
        · exact ⟨T₀, List.mem_cons_self .., hT0_root⟩
        · obtain ⟨T', hT', hT'r⟩ := hcov r' hr'' hne
          exact ⟨T', List.mem_cons_of_mem _ hT', hT'r⟩

private theorem buildForestAuxM_length_le {D : ℕ} (pts : List (DiscPoint D))
    (rs : List (DiscPoint D)) :
    (buildForestAuxM pts rs).ret.length ≤ rs.length := by
  induction rs with
  | nil => simp [buildForestAuxM]
  | cons r rs ih =>
    simp only [buildForestAuxM, TimeM.ret_bind, List.length_cons]
    split_ifs <;> simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons] <;> omega

private theorem buildForestAuxM_time {D : ℕ} (P : Finset (DiscPoint D))
    (rs : List (DiscPoint D)) :
    (buildForestAuxM P.toList rs).time ≤
      rs.length * P.card +
      rs.length * (12 * (2 ^ (D - 1) + 1) * (P.card + 1) * (D + Nat.clog 2 (P.card + 2) + 4)) := by
  induction rs with
  | nil => simp [buildForestAuxM]
  | cons r rs ih =>
    simp only [buildForestAuxM, TimeM.time_bind, List.length_cons]
    have hfilt : (filterSubtreeM r P.toList).time ≤ P.card := by
      have := filterSubtreeM_time r P.toList
      rwa [Finset.length_toList] at this
    set B := 12 * (2 ^ (D - 1) + 1) * (P.card + 1) * (D + Nat.clog 2 (P.card + 2) + 4)
    have hstep1 : (rs.length + 1) * P.card = rs.length * P.card + P.card := by ring
    have hstep2 : (rs.length + 1) * B = rs.length * B + B := by ring
    split_ifs with hempty
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      set sub := (filterSubtreeM r P.toList).ret
      have hsub_len : sub.length ≤ P.card := by
        change (filterSubtreeM r P.toList).ret.length ≤ P.card
        rw [filterSubtreeM_ret]
        exact (List.length_filter_le _ _).trans (by simp)
      have hsub_anc : ∀ p ∈ sub, DiscPoint.IsAncestorOrEq r p := fun p hp => by
        change p ∈ (filterSubtreeM r P.toList).ret at hp
        rw [filterSubtreeM_ret, List.mem_filter] at hp
        exact of_decide_eq_true hp.2
      have hbuild := buildCompressedQuadtreeM_time r sub hsub_anc
      have hbuild_le : (buildCompressedQuadtreeM r (filterSubtreeM r P.toList).ret hsub_anc).time ≤
          B := by
        dsimp only at hbuild
        refine hbuild.trans ?_
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (by omega)
        · have := Nat.clog_monotone 2 (show sub.length + 2 ≤ P.card + 2 by omega)
          omega
      omega

private theorem case1NodesM_length_le {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D)) :
    (case1NodesM trees T₁ us).ret.length ≤ us.length * 3 ^ (D - 1) := by
  induction us with
  | nil => simp [case1NodesM]
  | cons u us ih =>
    simp only [case1NodesM, TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_cons]
    have h1 := case1NeighborsM_length_le trees T₁ u.pt u.pt.horizNeighborFinset.toList
    have hcard : u.pt.horizNeighborFinset.toList.length ≤ 3 ^ (D - 1) := by
      rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]; exact Nat.sub_le _ _
    have hstep : (us.length + 1) * 3 ^ (D - 1) = 3 ^ (D - 1) + us.length * 3 ^ (D - 1) := by ring
    omega

private theorem case1NodesM_time {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D)) (n : ℕ)
    (hpts : ∀ T ∈ trees, T.points.card ≤ n) (hT1 : T₁.points.card ≤ n) :
    (case1NodesM trees T₁ us).time ≤
      us.length * (3 ^ (D - 1) * (trees.length + 2 * Nat.clog 2 (n + 1))) := by
  induction us with
  | nil => simp [case1NodesM]
  | cons u us ih =>
    simp only [case1NodesM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
    have h1 := case1NeighborsM_time trees T₁ u.pt u.pt.horizNeighborFinset.toList n hpts hT1
    have hcard : u.pt.horizNeighborFinset.toList.length ≤ 3 ^ (D - 1) := by
      rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]; exact Nat.sub_le _ _
    have h1' : (case1NeighborsM trees T₁ u.pt u.pt.horizNeighborFinset.toList).time ≤
        3 ^ (D - 1) * (trees.length + 2 * Nat.clog 2 (n + 1)) :=
      h1.trans (Nat.mul_le_mul_right _ hcard)
    have hstep : (us.length + 1) * (3 ^ (D - 1) * (trees.length + 2 * Nat.clog 2 (n + 1))) =
        3 ^ (D - 1) * (trees.length + 2 * Nat.clog 2 (n + 1)) +
        us.length * (3 ^ (D - 1) * (trees.length + 2 * Nat.clog 2 (n + 1))) := by ring
    omega

private theorem case1NodesM_valid {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D))
    (hus : ∀ u ∈ us, DiscPoint.IsAncestorOrEq T₁.root u.pt) :
    ∀ e ∈ (case1NodesM trees T₁ us).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      DiscPoint.IsAncestorOrEq T₁.root e.1 ∧
      ∃ T₂ ∈ trees, DiscPoint.IsAncestorOrEq T₂.root e.2 := by
  induction us with
  | nil => simp [case1NodesM]
  | cons u us ih =>
    intro e he
    simp only [case1NodesM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at he
    rcases he with he1 | he2
    · exact case1NeighborsM_valid trees T₁ u.pt u.pt.horizNeighborFinset.toList
        (hus u (List.mem_cons_self ..))
        (fun v hv => DiscPoint.mem_horizNeighborFinset_iff.mp (Finset.mem_toList.mp hv)) e he1
    · exact ih (fun w hw => hus w (List.mem_cons_of_mem _ hw)) e he2

private theorem case1NodesM_mem {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (u v : DiscPoint D) (us : List (ZOrderKey D))
    (hu : (⟨u⟩ : ZOrderKey D) ∈ us) (hnbr : DiscPoint.IsHorizNeighbor u v)
    (hfind : (findTreeM v trees).ret = some T₂)
    (h1 : ∃ p ∈ T₁.points, DiscPoint.IsAncestorOrEq u p)
    (h2 : ∃ q ∈ T₂.points, DiscPoint.IsAncestorOrEq v q) :
    (u, v) ∈ (case1NodesM trees T₁ us).ret := by
  induction us with
  | nil => cases hu
  | cons w ws ih =>
    simp only [case1NodesM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append]
    rcases List.mem_cons.mp hu with rfl | hu'
    · left
      exact case1NeighborsM_mem trees T₁ T₂ u v u.horizNeighborFinset.toList
        (Finset.mem_toList.mpr (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr)) hfind h1 h2
    · exact Or.inr (ih hu')

private theorem case1AllM_length_le {D : ℕ} (allTrees ts : List (CompressedQuadtree D)) (N : ℕ)
    (hN : ∀ T ∈ ts, T.nodes.card ≤ N) :
    (case1AllM allTrees ts).ret.length ≤ ts.length * (N * 3 ^ (D - 1)) := by
  induction ts with
  | nil => simp [case1AllM]
  | cons T rest ih =>
    simp only [case1AllM, TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_cons]
    have h1 := case1NodesM_length_le allTrees T T.sortedNodes.toList
    have hlen : T.sortedNodes.toList.length ≤ N := by
      rw [Array.length_toList, T.sortedNodes_size]; exact hN T (List.mem_cons_self ..)
    have h1' : (case1NodesM allTrees T T.sortedNodes.toList).ret.length ≤ N * 3 ^ (D - 1) :=
      h1.trans (Nat.mul_le_mul_right _ hlen)
    have hih := ih (fun T' h' => hN T' (List.mem_cons_of_mem _ h'))
    have hstep : (rest.length + 1) * (N * 3 ^ (D - 1)) =
        N * 3 ^ (D - 1) + rest.length * (N * 3 ^ (D - 1)) := by ring
    omega

private theorem case1AllM_time {D : ℕ} (allTrees ts : List (CompressedQuadtree D)) (n N : ℕ)
    (hpts : ∀ T ∈ allTrees, T.points.card ≤ n)
    (hts_sub : ∀ T ∈ ts, T ∈ allTrees)
    (hN : ∀ T ∈ ts, T.nodes.card ≤ N) :
    (case1AllM allTrees ts).time ≤
      ts.length * (N * (3 ^ (D - 1) * (allTrees.length + 2 * Nat.clog 2 (n + 1)))) := by
  induction ts with
  | nil => simp [case1AllM]
  | cons T rest ih =>
    simp only [case1AllM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
    have h1 := case1NodesM_time allTrees T T.sortedNodes.toList n hpts
      (hpts T (hts_sub T (List.mem_cons_self ..)))
    have hlen : T.sortedNodes.toList.length ≤ N := by
      rw [Array.length_toList, T.sortedNodes_size]; exact hN T (List.mem_cons_self ..)
    have h1' := h1.trans (Nat.mul_le_mul_right _ hlen)
    have hih := ih (fun T' h' => hts_sub T' (List.mem_cons_of_mem _ h'))
      (fun T' h' => hN T' (List.mem_cons_of_mem _ h'))
    set B := N * (3 ^ (D - 1) * (allTrees.length + 2 * Nat.clog 2 (n + 1)))
    have hstep : (rest.length + 1) * B = B + rest.length * B := by ring
    omega

private theorem case1AllM_valid {D : ℕ} (allTrees ts : List (CompressedQuadtree D))
    (hts_sub : ∀ T ∈ ts, T ∈ allTrees) :
    ∀ e ∈ (case1AllM allTrees ts).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      (∃ T₁ ∈ allTrees, DiscPoint.IsAncestorOrEq T₁.root e.1) ∧
      (∃ T₂ ∈ allTrees, DiscPoint.IsAncestorOrEq T₂.root e.2) := by
  induction ts with
  | nil => simp [case1AllM]
  | cons T rest ih =>
    intro e he
    simp only [case1AllM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at he
    rcases he with he1 | he2
    · have hv := case1NodesM_valid allTrees T T.sortedNodes.toList
        (fun u hu => T.nodes_sub ((T.sortedNodes_mem u).mp hu)) e he1
      exact ⟨hv.1, ⟨T, hts_sub T (List.mem_cons_self ..), hv.2.1⟩, hv.2.2⟩
    · exact ih (fun T' h' => hts_sub T' (List.mem_cons_of_mem _ h')) e he2

private theorem case1AllM_mem {D : ℕ} (allTrees ts : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (u v : DiscPoint D)
    (hT1 : T₁ ∈ ts) (hu : u ∈ T₁.nodes) (hnbr : DiscPoint.IsHorizNeighbor u v)
    (hfind : (findTreeM v allTrees).ret = some T₂)
    (h1 : ∃ p ∈ T₁.points, DiscPoint.IsAncestorOrEq u p)
    (h2 : ∃ q ∈ T₂.points, DiscPoint.IsAncestorOrEq v q) :
    (u, v) ∈ (case1AllM allTrees ts).ret := by
  induction ts with
  | nil => cases hT1
  | cons T rest ih =>
    simp only [case1AllM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append]
    rcases List.mem_cons.mp hT1 with rfl | hT1'
    · left
      exact case1NodesM_mem allTrees T₁ T₂ u v T₁.sortedNodes.toList
        ((T₁.sortedNodes_mem ⟨u⟩).mpr hu) hnbr hfind h1 h2
    · exact Or.inr (ih hT1')

private theorem case2NodesM_length_le {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D)) :
    (case2NodesM trees T₁ us).ret.length ≤ us.length * 3 ^ (D - 1) := by
  induction us with
  | nil => simp [case2NodesM]
  | cons u us ih =>
    simp only [case2NodesM, TimeM.ret_bind, List.length_cons]
    have hstep : (us.length + 1) * 3 ^ (D - 1) = 3 ^ (D - 1) + us.length * 3 ^ (D - 1) := by ring
    split_ifs
    · simp only [TimeM.ret_bind]
      cases (succStrictInSortedM T₁.sortedNodes u).ret with
      | none =>
        simp only [TimeM.ret_pure]
        rw [hstep]
        exact ih.trans (Nat.le_add_left _ _)
      | some c₁ =>
        dsimp only
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_append]
        have h1 := case2NeighborsM_length_le trees T₁ c₁ u.pt.horizNeighborFinset.toList
        have hcard : u.pt.horizNeighborFinset.toList.length ≤ 3 ^ (D - 1) := by
          rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]; exact Nat.sub_le _ _
        rw [hstep]
        exact Nat.add_le_add (h1.trans hcard) ih
    · simp only [TimeM.ret_pure]
      rw [hstep]
      exact ih.trans (Nat.le_add_left _ _)

private theorem case2NodesM_time {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D)) (n L : ℕ)
    (hpts : ∀ T ∈ trees, T.points.card ≤ n)
    (hlogN : ∀ T ∈ trees, Nat.clog 2 (T.nodes.card + 1) ≤ L)
    (hlogP : Nat.clog 2 (n + 1) ≤ L) (hT1 : T₁ ∈ trees) :
    (case2NodesM trees T₁ us).time ≤
      us.length * (2 ^ (D - 1) * L + L +
        3 ^ (D - 1) * (trees.length + (2 ^ (D - 1) + 3) * L + 2)) := by
  induction us with
  | nil => simp [case2NodesM]
  | cons u us ih =>
    simp only [case2NodesM, TimeM.time_bind, List.length_cons]
    set B := 2 ^ (D - 1) * L + L + 3 ^ (D - 1) * (trees.length + (2 ^ (D - 1) + 3) * L + 2)
    have hstep : (us.length + 1) * B = B + us.length * B := by ring
    have hcnt : (countNonemptyChildrenPointsM T₁ u.pt).time ≤ 2 ^ (D - 1) * L :=
      (countNonemptyChildrenPointsM_time T₁ u.pt).trans
        (Nat.mul_le_mul_left _ ((Nat.clog_monotone 2 (by have := hpts T₁ hT1; omega)).trans hlogP))
    split_ifs
    · simp only [TimeM.time_bind]
      have hsucc : (succStrictInSortedM T₁.sortedNodes u).time ≤ L := by
        have := succStrictInSortedM_time T₁.sortedNodes u
        rw [T₁.sortedNodes_size] at this
        exact this.trans (hlogN T₁ hT1)
      cases (succStrictInSortedM T₁.sortedNodes u).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some c₁ =>
        simp only [TimeM.time_bind, TimeM.time_pure]
        have hn := case2NeighborsM_time trees T₁ c₁ u.pt.horizNeighborFinset.toList n L
          hpts hlogN hlogP
        have hcard : u.pt.horizNeighborFinset.toList.length ≤ 3 ^ (D - 1) := by
          rw [Finset.length_toList, DiscPoint.card_horizNeighborFinset]; exact Nat.sub_le _ _
        have hn' := hn.trans (Nat.mul_le_mul_right _ hcard)
        omega
    · simp only [TimeM.time_pure]; omega

private theorem case2NodesM_valid {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ : CompressedQuadtree D) (us : List (ZOrderKey D)) :
    ∀ e ∈ (case2NodesM trees T₁ us).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      DiscPoint.IsAncestorOrEq T₁.root e.1 ∧
      ∃ T₂ ∈ trees, DiscPoint.IsAncestorOrEq T₂.root e.2 := by
  induction us with
  | nil => simp [case2NodesM]
  | cons u us ih =>
    intro e he
    simp only [case2NodesM, TimeM.ret_bind] at he
    split_ifs at he
    · simp only [TimeM.ret_bind] at he
      cases hs : (succStrictInSortedM T₁.sortedNodes u).ret with
      | none => rw [hs] at he; dsimp only at he; simp only [TimeM.ret_pure] at he; exact ih e he
      | some c₁ =>
        rw [hs] at he
        dsimp only at he
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at he
        rcases he with he1 | he2
        · exact case2NeighborsM_valid trees T₁ c₁ u.pt.horizNeighborFinset.toList e he1
        · exact ih e he2
    · simp only [TimeM.ret_pure] at he; exact ih e he

private theorem case2NodesM_mem {D : ℕ} (trees : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (ν₁ ν₂ w₂ : DiscPoint D) (us : List (ZOrderKey D))
    (hν₁ : (⟨ν₁⟩ : ZOrderKey D) ∈ us) (hcomp₁ : T₁.IsCompressed ν₁)
    (hnbr : DiscPoint.IsHorizNeighbor ν₁ w₂)
    (hfind : (findTreeM w₂ trees).ret = some T₂)
    (hq : (T₂.cellQueryUpperM w₂).ret = some ν₂) (hcomp₂ : T₂.IsCompressed ν₂)
    (hcond : DiscPoint.IsHorizNeighbor (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂))
        (bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₁.root (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₂.root (bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂))) :
    (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂),
      bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂)) ∈ (case2NodesM trees T₁ us).ret := by
  induction us with
  | nil => cases hν₁
  | cons u us ih =>
    simp only [case2NodesM, TimeM.ret_bind]
    rcases List.mem_cons.mp hν₁ with rfl | hν₁'
    · obtain ⟨hν₁_mem, hν₁_cnt⟩ := (T₁.isCompressed_iff ν₁).mp hcomp₁
      rw [countNonemptyChildrenPointsM_eq T₁ hν₁_mem, hν₁_cnt]
      simp only [↓reduceIte, TimeM.ret_bind, succStrictInSortedM_eq_compChild T₁ hcomp₁,
        TimeM.ret_pure, List.mem_append]
      left
      exact case2NeighborsM_mem trees T₁ T₂ (T₁.compChild ν₁) ν₂ w₂
        ν₁.horizNeighborFinset.toList
        (Finset.mem_toList.mpr (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr))
        hfind hq hcomp₂ hcond
    · have hm := ih hν₁'
      split_ifs
      · simp only [TimeM.ret_bind]
        cases (succStrictInSortedM T₁.sortedNodes u).ret with
        | none => simpa using hm
        | some c₁ =>
          dsimp only
          simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append]
          exact Or.inr hm
      · simpa using hm

private theorem case2AllM_length_le {D : ℕ} (allTrees ts : List (CompressedQuadtree D)) (N : ℕ)
    (hN : ∀ T ∈ ts, T.nodes.card ≤ N) :
    (case2AllM allTrees ts).ret.length ≤ ts.length * (N * 3 ^ (D - 1)) := by
  induction ts with
  | nil => simp [case2AllM]
  | cons T rest ih =>
    simp only [case2AllM, TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_cons]
    have h1 := case2NodesM_length_le allTrees T T.sortedNodes.toList
    have hlen : T.sortedNodes.toList.length ≤ N := by
      rw [Array.length_toList, T.sortedNodes_size]; exact hN T (List.mem_cons_self ..)
    have h1' := h1.trans (Nat.mul_le_mul_right _ hlen)
    have hih := ih (fun T' h' => hN T' (List.mem_cons_of_mem _ h'))
    have hstep : (rest.length + 1) * (N * 3 ^ (D - 1)) =
        N * 3 ^ (D - 1) + rest.length * (N * 3 ^ (D - 1)) := by ring
    omega

private theorem case2AllM_time {D : ℕ} (allTrees ts : List (CompressedQuadtree D)) (n N L : ℕ)
    (hpts : ∀ T ∈ allTrees, T.points.card ≤ n)
    (hlogN : ∀ T ∈ allTrees, Nat.clog 2 (T.nodes.card + 1) ≤ L)
    (hlogP : Nat.clog 2 (n + 1) ≤ L)
    (hts_sub : ∀ T ∈ ts, T ∈ allTrees) (hN : ∀ T ∈ ts, T.nodes.card ≤ N) :
    (case2AllM allTrees ts).time ≤
      ts.length * (N * (2 ^ (D - 1) * L + L +
        3 ^ (D - 1) * (allTrees.length + (2 ^ (D - 1) + 3) * L + 2))) := by
  induction ts with
  | nil => simp [case2AllM]
  | cons T rest ih =>
    simp only [case2AllM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
    have h1 := case2NodesM_time allTrees T T.sortedNodes.toList n L hpts hlogN hlogP
      (hts_sub T (List.mem_cons_self ..))
    have hlen : T.sortedNodes.toList.length ≤ N := by
      rw [Array.length_toList, T.sortedNodes_size]; exact hN T (List.mem_cons_self ..)
    have h1' := h1.trans (Nat.mul_le_mul_right _ hlen)
    have hih := ih (fun T' h' => hts_sub T' (List.mem_cons_of_mem _ h'))
      (fun T' h' => hN T' (List.mem_cons_of_mem _ h'))
    set B := N * (2 ^ (D - 1) * L + L +
      3 ^ (D - 1) * (allTrees.length + (2 ^ (D - 1) + 3) * L + 2))
    have hstep : (rest.length + 1) * B = B + rest.length * B := by ring
    omega

private theorem case2AllM_valid {D : ℕ} (allTrees ts : List (CompressedQuadtree D))
    (hts_sub : ∀ T ∈ ts, T ∈ allTrees) :
    ∀ e ∈ (case2AllM allTrees ts).ret,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      (∃ T₁ ∈ allTrees, DiscPoint.IsAncestorOrEq T₁.root e.1) ∧
      (∃ T₂ ∈ allTrees, DiscPoint.IsAncestorOrEq T₂.root e.2) := by
  induction ts with
  | nil => simp [case2AllM]
  | cons T rest ih =>
    intro e he
    simp only [case2AllM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at he
    rcases he with he1 | he2
    · have hv := case2NodesM_valid allTrees T T.sortedNodes.toList e he1
      exact ⟨hv.1, ⟨T, hts_sub T (List.mem_cons_self ..), hv.2.1⟩, hv.2.2⟩
    · exact ih (fun T' h' => hts_sub T' (List.mem_cons_of_mem _ h')) e he2

private theorem case2AllM_mem {D : ℕ} (allTrees ts : List (CompressedQuadtree D))
    (T₁ T₂ : CompressedQuadtree D) (ν₁ ν₂ w₂ : DiscPoint D)
    (hT1 : T₁ ∈ ts) (hcomp₁ : T₁.IsCompressed ν₁)
    (hnbr : DiscPoint.IsHorizNeighbor ν₁ w₂)
    (hfind : (findTreeM w₂ allTrees).ret = some T₂)
    (hq : (T₂.cellQueryUpperM w₂).ret = some ν₂) (hcomp₂ : T₂.IsCompressed ν₂)
    (hcond : DiscPoint.IsHorizNeighbor (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂))
        (bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₁.root (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂)) ∧
      DiscPoint.IsAncestorOrEq T₂.root (bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂))) :
    (bridgeLeft (T₁.compChild ν₁) (T₂.compChild ν₂),
      bridgeRight (T₁.compChild ν₁) (T₂.compChild ν₂)) ∈ (case2AllM allTrees ts).ret := by
  induction ts with
  | nil => cases hT1
  | cons T rest ih =>
    simp only [case2AllM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append]
    rcases List.mem_cons.mp hT1 with rfl | hT1'
    · left
      exact case2NodesM_mem allTrees T₁ T₂ ν₁ ν₂ w₂ T₁.sortedNodes.toList
        ((T₁.sortedNodes_mem ⟨ν₁⟩).mpr ((T₁.isCompressed_iff ν₁).mp hcomp₁).1)
        hcomp₁ hnbr hfind hq hcomp₂ hcond
    · exact Or.inr (ih hT1')

/-! ### Full `TimeM ℕ` discrete spanner construction (`buildDiscreteSpannerM`) -/

/-- Pure computational pipeline for constructing the discrete 2-additive spanner in `TimeM ℕ`. -/
noncomputable def buildDiscreteSpannerRawM {D : ℕ} (P : Finset (DiscPoint D)) :
    TimeM ℕ (List (CompressedQuadtree D) × List (DiscPoint D × DiscPoint D) ×
      List (List (ZOrderKey D) × List (DiscPoint D × DiscPoint D))) := do
  let M := boundingLevel P
  let trees ← buildForestAuxM P.toList (orthantRoots D M).toList
  let activeRoots := trees.map CompressedQuadtree.root
  let c1 ← case1AllM trees trees
  let c2 ← case2AllM trees trees
  let rp ← rootPairsM activeRoots activeRoots
  let horizPairs := c1 ++ c2 ++ rp
  let ep ← endpointsM horizPairs
  let rawPts := P.toList ++ activeRoots ++ ep
  let orthTrees ← buildOrthantTreesM rawPts activeRoots
  pure (trees, horizPairs, orthTrees)

/-- **Genuine `TimeM ℕ` 2-additive discrete spanner construction (`th:spanner_d1`,
`main.tex:946-953`)**: given any finite nonempty `P : Finset (DiscPoint D)`, constructs
`DiscreteSpanner P` in $2^{O(D)} n \log n$ ticks with $2^{O(D)} n$ vertices and edges. -/
noncomputable def buildDiscreteSpannerM {D : ℕ} (P : Finset (DiscPoint D)) (hP : P.Nonempty) :
    TimeM ℕ (DiscreteSpanner P) := do
  let _ ← buildDiscreteSpannerRawM P
  let M := boundingLevel P
  let allRootsList := (orthantRoots D M).toList
  let trees := (buildForestAuxM P.toList allRootsList).ret
  let activeRootsList := trees.map CompressedQuadtree.root
  let c1 := (case1AllM trees trees).ret
  let c2 := (case2AllM trees trees).ret
  let rp := (rootPairsM activeRootsList activeRootsList).ret
  let horizPairs := c1 ++ c2 ++ rp
  let ep := (endpointsM horizPairs).ret
  let rawPts := P.toList ++ activeRootsList ++ ep
  let orthTrees := (buildOrthantTreesM rawPts activeRootsList).ret
  let V : Finset (DiscPoint D) :=
    (orthTrees.flatMap fun t => t.1.map ZOrderKey.pt).toFinset
  let hEdges : Finset (Sym2 (DiscPoint D)) :=
    (horizPairs.map fun e => s(e.1, e.2)).toFinset
  let vEdges : Finset (Sym2 (DiscPoint D)) :=
    (orthTrees.flatMap fun t => t.2.map fun e => s(e.1, e.2)).toFinset
  let E : Finset (Sym2 (DiscPoint D)) := hEdges ∪ vEdges
  have hforest := buildForestAuxM_spec P M allRootsList (Finset.nodup_toList _)
    (fun r hr => Finset.mem_toList.mp hr)
  have htrees_spec := hforest.1
  have hactive_sub_orth : ∀ r ∈ activeRootsList, r ∈ orthantRoots D M := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨T, hT, rfl⟩ := hr
    exact (htrees_spec T hT).2.1
  have horth_spec : ∀ r ∈ activeRootsList,
      let sub := (filterSubtreeM r rawPts).ret
      let res := (lcaCloseAndTreeEdgesM r sub).ret
      let Vr := (res.1.map ZOrderKey.pt).toFinset
      r ∈ Vr ∧ (∀ p ∈ sub, p ∈ Vr) ∧ (∀ v ∈ Vr, DiscPoint.IsAncestorOrEq r v) ∧
      (∀ a ∈ Vr, ∀ b ∈ Vr, ∀ c, cellLCA a b = some c → c ∈ Vr) ∧
      (∀ e ∈ res.2, e.1 ∈ Vr ∧ e.2 ∈ Vr ∧ DiscPoint.IsAncestor e.1 e.2) ∧
      (∀ v ∈ Vr, v ≠ r →
        ∃ p ∈ Vr, (p, v) ∈ res.2 ∧ DiscPoint.IsAncestor p v ∧
          ∀ a ∈ Vr, DiscPoint.IsAncestor a v → DiscPoint.IsAncestorOrEq a p) := by
    intro r _
    have hs := lcaCloseAndTreeEdgesM_spec r (filterSubtreeM r rawPts).ret (fun p hp => by
      rw [filterSubtreeM_ret, List.mem_filter] at hp; exact of_decide_eq_true hp.2)
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  have hmem_V_iff : ∀ x : DiscPoint D,
      x ∈ V ↔ ∃ r ∈ activeRootsList,
        x ∈ ((lcaCloseAndTreeEdgesM r (filterSubtreeM r rawPts).ret).ret.1.map
          ZOrderKey.pt).toFinset := by
    intro x
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      rw [buildOrthantTreesM_mem_iff] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      exact ⟨r, hr, y, hy, rfl⟩
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨_, (buildOrthantTreesM_mem_iff _ _ _).mpr ⟨r, hr, rfl⟩, y, hy, rfl⟩
  have hhoriz_valid : ∀ e ∈ horizPairs,
      DiscPoint.IsHorizNeighbor e.1 e.2 ∧
      (∃ r₁ ∈ activeRootsList, DiscPoint.IsAncestorOrEq r₁ e.1) ∧
      (∃ r₂ ∈ activeRootsList, DiscPoint.IsAncestorOrEq r₂ e.2) := by
    intro e he
    simp only [horizPairs, List.mem_append] at he
    rcases he with (he1 | he2) | he3
    · obtain ⟨hnbr, ⟨T₁, hT₁, ha1⟩, ⟨T₂, hT₂, ha2⟩⟩ :=
        case1AllM_valid trees trees (fun _ h => h) e he1
      exact ⟨hnbr, ⟨T₁.root, List.mem_map_of_mem hT₁, ha1⟩,
        ⟨T₂.root, List.mem_map_of_mem hT₂, ha2⟩⟩
    · obtain ⟨hnbr, ⟨T₁, hT₁, ha1⟩, ⟨T₂, hT₂, ha2⟩⟩ :=
        case2AllM_valid trees trees (fun _ h => h) e he2
      exact ⟨hnbr, ⟨T₁.root, List.mem_map_of_mem hT₁, ha1⟩,
        ⟨T₂.root, List.mem_map_of_mem hT₂, ha2⟩⟩
    · obtain ⟨h1, h2, hne⟩ := (rootPairsM_mem_iff _ _ e).mp he3
      have ho1 := hactive_sub_orth e.1 h1
      have ho2 := hactive_sub_orth e.2 h2
      have hhd := orthantRoots_horizDist_le_one ho1 ho2
      have hlev : e.1.level = e.2.level :=
        (orthantRoots_level ho1).trans (orthantRoots_level ho2).symm
      have hhd1 : DiscPoint.horizDist e.1 e.2 = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd with h0 | h1'
        · exact absurd ((DiscPoint.horizDist_eq_zero_iff hlev).mp h0) hne
        · exact h1'
      exact ⟨DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr ⟨hlev, hhd1⟩,
        ⟨e.1, h1, DiscPoint.isAncestorOrEq_of_ancestor e.1 0⟩,
        ⟨e.2, h2, DiscPoint.isAncestorOrEq_of_ancestor e.2 0⟩⟩
  have hraw_mem_V : ∀ x ∈ rawPts, ∀ r ∈ activeRootsList, DiscPoint.IsAncestorOrEq r x → x ∈ V := by
    intro x hx r hr hrx
    rw [hmem_V_iff]
    refine ⟨r, hr, (horth_spec r hr).2.1 x ?_⟩
    rw [filterSubtreeM_ret, List.mem_filter, decide_eq_true_eq]
    exact ⟨hx, hrx⟩
  have hP_sub : P ⊆ V := by
    intro p hp
    set r := p.ancestor (M - p.level).toNat
    have hr_orth : r ∈ orthantRoots D M := ancestor_boundingLevel_mem_orthantRoots hp
    have hr_anc : DiscPoint.IsAncestorOrEq r p := DiscPoint.isAncestorOrEq_of_ancestor p _
    have hne : (P.filter fun q => DiscPoint.IsAncestorOrEq r q).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hp, hr_anc⟩⟩
    obtain ⟨T, hT, hTr⟩ := hforest.2.2 r (Finset.mem_toList.mpr hr_orth) hne
    have hr_act : r ∈ activeRootsList := List.mem_map.mpr ⟨T, hT, hTr⟩
    exact hraw_mem_V p (by simp [rawPts, hp]) r hr_act hr_anc
  have hE_valid : ∀ u v, s(u, v) ∈ E → u ∈ V ∧ v ∈ V ∧ u ≠ v := by
    intro u v huv
    rw [Finset.mem_union] at huv
    rcases huv with hh | hv
    · simp only [hEdges, List.mem_toFinset, List.mem_map] at hh
      obtain ⟨e, he, hsym⟩ := hh
      obtain ⟨hnbr, ⟨r₁, hr₁, ha1⟩, ⟨r₂, hr₂, ha2⟩⟩ := hhoriz_valid e he
      have h1_in : e.1 ∈ V := hraw_mem_V e.1
        (by
          simp only [rawPts, List.mem_append]; right
          exact (mem_endpointsM_iff _ _).mpr ⟨e, he, Or.inl rfl⟩)
        r₁ hr₁ ha1
      have h2_in : e.2 ∈ V := hraw_mem_V e.2
        (by
          simp only [rawPts, List.mem_append]; right
          exact (mem_endpointsM_iff _ _).mpr ⟨e, he, Or.inr rfl⟩)
        r₂ hr₂ ha2
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1_in, h2_in, hnbr.2.1⟩
      · exact ⟨h2_in, h1_in, hnbr.2.1.symm⟩
    · simp only [vEdges, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hv
      obtain ⟨t, ht, e, he, hsym⟩ := hv
      rw [buildOrthantTreesM_mem_iff] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      obtain ⟨h1, h2, hanc⟩ := (horth_spec r hr).2.2.2.2.1 e he
      have h1_in : e.1 ∈ V := (hmem_V_iff e.1).mpr ⟨r, hr, h1⟩
      have h2_in : e.2 ∈ V := (hmem_V_iff e.2).mpr ⟨r, hr, h2⟩
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1_in, h2_in, hanc.ne⟩
      · exact ⟨h2_in, h1_in, hanc.ne.symm⟩
  let G : SimpleGraph { v : DiscPoint D // v ∈ V } :=
    { Adj := fun u v => s(u.1, v.1) ∈ E
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => (hE_valid u.1 u.1 h).2.2 rfl⟩ }
  let wFn : Sym2 { v : DiscPoint D // v ∈ V } → ℝ :=
    Sym2.lift ⟨fun u v => (d1 u.1 v.1 : ℝ), fun u v => by simp [d1_comm]⟩
  have hw_eq : ∀ u v : { v : DiscPoint D // v ∈ V }, wFn s(u, v) = (d1 u.1 v.1 : ℝ) :=
    fun _ _ => rfl
  have hactive_sub_V : activeRootsList.toFinset ⊆ V := by
    intro r hr
    rw [List.mem_toFinset] at hr
    exact (hmem_V_iff r).mpr ⟨r, hr, (horth_spec r hr).1⟩
  have hV_cover : ∀ v ∈ V, ∃ r ∈ activeRootsList.toFinset, DiscPoint.IsAncestorOrEq r v := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := (hmem_V_iff v).mp hv
    exact ⟨r, List.mem_toFinset.mpr hr, (horth_spec r hr).2.2.1 v hvr⟩
  have hvert_walk : ∀ u v : { x : DiscPoint D // x ∈ V },
      DiscPoint.IsAncestorOrEq u.1 v.1 →
      ∃ w : G.Walk v u, SimpleGraph.walkLength wFn w = (d1 v.1 u.1 : ℝ) := by
    intro u v huv
    obtain ⟨ru, hru, hur⟩ := (hmem_V_iff u.1).mp u.2
    obtain ⟨rv, hrv, hvr⟩ := (hmem_V_iff v.1).mp v.2
    have hru_eq : ru = rv := orthantRoots_disjoint_ancestor (hactive_sub_orth ru hru)
      (hactive_sub_orth rv hrv) (((horth_spec ru hru).2.2.1 u.1 hur).trans huv)
      ((horth_spec rv hrv).2.2.1 v.1 hvr)
    subst hru_eq
    set Vr := ((lcaCloseAndTreeEdgesM ru (filterSubtreeM ru rawPts).ret).ret.1.map
      ZOrderKey.pt).toFinset
    -- Strong induction on `(u.1.level - v.1.level).toNat`
    suffices h : ∀ k : ℕ, ∀ v' : { x : DiscPoint D // x ∈ V }, v'.1 ∈ Vr →
        DiscPoint.IsAncestorOrEq u.1 v'.1 → (u.1.level - v'.1.level).toNat = k →
        ∃ w : G.Walk v' u, SimpleGraph.walkLength wFn w = (d1 v'.1 u.1 : ℝ) from
      h (u.1.level - v.1.level).toNat v hvr huv rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v' hv' huv' hk
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp huv' with heq | hstrict
      · have hsub : v' = u := Subtype.ext heq.symm
        subst hsub
        exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · have hv'_ne : v'.1 ≠ ru := by
          intro heq
          have hu_sub := (horth_spec ru hru).2.2.1 u.1 hur
          have h1 := (DiscPoint.isAncestorOrEq_iff.mp hu_sub).1
          have h2 := hstrict.level_lt
          rw [heq] at h2; omega
        obtain ⟨p, hp_Vr, hp_edge, hp_anc, hp_deep⟩ := (horth_spec ru hru).2.2.2.2.2 v'.1 hv' hv'_ne
        have hp_V : p ∈ V := (hmem_V_iff p).mpr ⟨ru, hru, hp_Vr⟩
        have hup : DiscPoint.IsAncestorOrEq u.1 p := hp_deep u.1 hur hstrict
        have hlt_k : (u.1.level - p.level).toNat < k := by
          have l1 := hp_anc.level_lt
          have l2 := (DiscPoint.isAncestorOrEq_iff.mp hup).1
          omega
        obtain ⟨w_rest, hw_rest⟩ := ih _ hlt_k ⟨p, hp_V⟩ hp_Vr hup rfl
        have hadj : G.Adj v' ⟨p, hp_V⟩ := by
          change s(v'.1, p) ∈ E
          rw [Finset.mem_union]; right
          rw [Sym2.eq_swap]
          simp only [vEdges, List.mem_toFinset, List.mem_flatMap, List.mem_map]
          exact ⟨_, (buildOrthantTreesM_mem_iff _ _ _).mpr ⟨ru, hru, rfl⟩, (p, v'.1), hp_edge, rfl⟩
        refine ⟨SimpleGraph.Walk.cons hadj w_rest, ?_⟩
        rw [SimpleGraph.walkLength_cons, hw_eq, hw_rest]
        have hd1_vp : d1 v'.1 p = (p.level - v'.1.level).toNat :=
          d1_of_isAncestorOrEq (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hp_anc))
        have hd1_pu : d1 p u.1 = (u.1.level - p.level).toNat := d1_of_isAncestorOrEq hup
        have hd1_vu : d1 v'.1 u.1 = (u.1.level - v'.1.level).toNat := d1_of_isAncestorOrEq huv'
        have l1 := hp_anc.level_lt
        have l2 := (DiscPoint.isAncestorOrEq_iff.mp hup).1
        rw [hd1_vp, hd1_pu, hd1_vu]
        have hnat : (p.level - v'.1.level).toNat + (u.1.level - p.level).toNat =
            (u.1.level - v'.1.level).toNat := by omega
        exact_mod_cast hnat
  have hG_conn : G.Connected := by
    obtain ⟨p₀, hp₀⟩ := hP
    have hne : Nonempty { v : DiscPoint D // v ∈ V } := ⟨⟨p₀, hP_sub hp₀⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨ru, hru, hur⟩ := hV_cover u.1 u.2
    obtain ⟨rv, hrv, hvr⟩ := hV_cover v.1 v.2
    obtain ⟨w1, _⟩ := hvert_walk ⟨ru, hactive_sub_V hru⟩ u hur
    obtain ⟨w2, _⟩ := hvert_walk ⟨rv, hactive_sub_V hrv⟩ v hvr
    by_cases heq : ru = rv
    · have : (⟨ru, hactive_sub_V hru⟩ : { x // x ∈ V }) = ⟨rv, hactive_sub_V hrv⟩ :=
        Subtype.ext heq
      rw [this] at w1
      exact ⟨w1.append w2.reverse⟩
    · have hadj : G.Adj ⟨ru, hactive_sub_V hru⟩ ⟨rv, hactive_sub_V hrv⟩ := by
        change s(ru, rv) ∈ E
        rw [Finset.mem_union]; left
        simp only [hEdges, List.mem_toFinset, List.mem_map]
        refine ⟨(ru, rv), ?_, rfl⟩
        simp only [horizPairs, List.mem_append]; right
        exact (rootPairsM_mem_iff _ _ (ru, rv)).mpr
          ⟨List.mem_toFinset.mp hru, List.mem_toFinset.mp hrv, heq⟩
      exact ⟨w1.append (SimpleGraph.Walk.cons hadj w2.reverse)⟩
  pure
    { vertices := V
      points_subset := hP_sub
      edges := E
      edges_valid := hE_valid
      weightedGraph :=
        { graph := G
          weight := wFn
          weight_pos := fun u v h => by
            rw [hw_eq]
            exact_mod_cast d1_pos_of_ne (hE_valid u.1 v.1 h).2.2
          connected := hG_conn }
      adj_iff := fun _ _ => Iff.rfl
      weight_eq := fun u v _ => hw_eq u v
      rootLevel := M
      activeRoots := activeRootsList.toFinset
      activeRoots_subset := fun r hr => hactive_sub_orth r (List.mem_toFinset.mp hr)
      activeRoots_subset_vertices := hactive_sub_V
      vertices_cover := hV_cover
      orthant_lca_closed := fun r hr u hu v hv hru hrv c hc => by
        have hr' := List.mem_toFinset.mp hr
        obtain ⟨r1, hr1, hu1⟩ := (hmem_V_iff u).mp hu
        obtain ⟨r2, hr2, hv2⟩ := (hmem_V_iff v).mp hv
        have heq1 : r = r1 := orthantRoots_disjoint_ancestor (hactive_sub_orth r hr')
          (hactive_sub_orth r1 hr1) hru ((horth_spec r1 hr1).2.2.1 u hu1)
        have heq2 : r = r2 := orthantRoots_disjoint_ancestor (hactive_sub_orth r hr')
          (hactive_sub_orth r2 hr2) hrv ((horth_spec r2 hr2).2.2.1 v hv2)
        subst heq1; subst heq2
        exact (hmem_V_iff c).mpr ⟨r, hr', (horth_spec r hr').2.2.2.1 u hu1 v hv2 c hc⟩
      horizEdges := hEdges
      horizEdges_subset := Finset.subset_union_left
      horizEdges_valid := fun u v huv => by
        simp only [hEdges, List.mem_toFinset, List.mem_map] at huv
        obtain ⟨e, he, hsym⟩ := huv
        have hn := (hhoriz_valid e he).1
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn
        · exact hn.symm
      activeRoots_horiz := fun r₁ hr₁ r₂ hr₂ hne => by
        simp only [hEdges, List.mem_toFinset, List.mem_map]
        refine ⟨(r₁, r₂), ?_, rfl⟩
        simp only [horizPairs, List.mem_append]; right
        exact (rootPairsM_mem_iff _ _ (r₁, r₂)).mpr
          ⟨List.mem_toFinset.mp hr₁, List.mem_toFinset.mp hr₂, hne⟩
      bridge_mem_horizEdges := fun p hp q hq hqp hpq => by
        set u := bridgeLeft p q
        set v := bridgeRight p q
        have hnbr : DiscPoint.IsHorizNeighbor u v := bridgeLeft_isHorizNeighbor_bridgeRight hqp hpq
        have hblM : bridgeLevel p q ≤ M := bridgeLevel_le_boundingLevel hp hq
        have rp_orth : p.ancestor (M - p.level).toNat ∈ orthantRoots D M :=
          ancestor_boundingLevel_mem_orthantRoots hp
        have rq_orth : q.ancestor (M - q.level).toNat ∈ orthantRoots D M :=
          ancestor_boundingLevel_mem_orthantRoots hq
        obtain ⟨T₁, hT₁, hT₁r⟩ := hforest.2.2 _ (Finset.mem_toList.mpr rp_orth)
          ⟨p, Finset.mem_filter.mpr ⟨hp, DiscPoint.isAncestorOrEq_of_ancestor p _⟩⟩
        obtain ⟨T₂, hT₂, hT₂r⟩ := hforest.2.2 _ (Finset.mem_toList.mpr rq_orth)
          ⟨q, Finset.mem_filter.mpr ⟨hq, DiscPoint.isAncestorOrEq_of_ancestor q _⟩⟩
        have hp_T1 : p ∈ T₁.points := by
          rw [(htrees_spec T₁ hT₁).2.2.1, Finset.mem_filter]
          exact ⟨hp, hT₁r ▸ DiscPoint.isAncestorOrEq_of_ancestor p _⟩
        have hq_T2 : q ∈ T₂.points := by
          rw [(htrees_spec T₂ hT₂).2.2.1, Finset.mem_filter]
          exact ⟨hq, hT₂r ▸ DiscPoint.isAncestorOrEq_of_ancestor q _⟩
        have hT1_u : DiscPoint.IsAncestorOrEq T₁.root u := by
          have h1 := (DiscPoint.isAncestorOrEq_iff.mp (bridgeLeft_isAncestorOrEq p q)).2
          rw [DiscPoint.isAncestorOrEq_iff]
          refine ⟨by rw [hT₁r]; simp [u]; omega, ?_⟩
          have hsum : (u.level - p.level).toNat + (T₁.root.level - u.level).toNat =
              (M - p.level).toNat := by
            rw [hT₁r]; simp [u]; have := le_bridgeLevel_left p q; omega
          calc u.ancestor (T₁.root.level - u.level).toNat
              = (p.ancestor (u.level - p.level).toNat).ancestor (T₁.root.level - u.level).toNat :=
                by rw [h1]
            _ = p.ancestor ((u.level - p.level).toNat + (T₁.root.level - u.level).toNat) :=
                (DiscPoint.ancestor_add p _ _).symm
            _ = p.ancestor (M - p.level).toNat := by rw [hsum]
            _ = T₁.root := hT₁r.symm
        have hT2_v : DiscPoint.IsAncestorOrEq T₂.root v := by
          have h2 := (DiscPoint.isAncestorOrEq_iff.mp (bridgeRight_isAncestorOrEq p q)).2
          rw [DiscPoint.isAncestorOrEq_iff]
          refine ⟨by rw [hT₂r]; simp [v]; omega, ?_⟩
          have hsum : (v.level - q.level).toNat + (T₂.root.level - v.level).toNat =
              (M - q.level).toNat := by
            rw [hT₂r]; simp [v]; have := le_bridgeLevel_right p q; omega
          calc v.ancestor (T₂.root.level - v.level).toNat
              = (q.ancestor (v.level - q.level).toNat).ancestor (T₂.root.level - v.level).toNat :=
                by rw [h2]
            _ = q.ancestor ((v.level - q.level).toNat + (T₂.root.level - v.level).toNat) :=
                (DiscPoint.ancestor_add q _ _).symm
            _ = q.ancestor (M - q.level).toNat := by rw [hsum]
            _ = T₂.root := hT₂r.symm
        have hfind_uniq : ∀ (T : CompressedQuadtree D) (x : DiscPoint D),
            T ∈ trees → DiscPoint.IsAncestorOrEq T.root x → (findTreeM x trees).ret = some T := by
          intro T x hT hTx
          apply findTreeM_eq_some_of_unique hT hTx
          intro T' hT' hT'x
          have hr_eq : T'.root = T.root := orthantRoots_disjoint_ancestor
            (htrees_spec T' hT').2.1 (htrees_spec T hT).2.1 hT'x hTx
          have hnd := hforest.2.1
          have htrees_nd : trees.Nodup := List.Nodup.of_map CompressedQuadtree.root hnd
          rw [List.nodup_map_iff_inj_on htrees_nd] at hnd
          exact hnd T' hT' T hT hr_eq
        -- Case split: is either `u ∈ T₁.nodes` or `v ∈ T₂.nodes`?
        by_cases hu_in : u ∈ T₁.nodes
        · simp only [hEdges, List.mem_toFinset, List.mem_map]
          refine ⟨(u, v), ?_, rfl⟩
          simp only [horizPairs, List.mem_append]; left; left
          exact case1AllM_mem trees trees T₁ T₂ u v hT₁ hu_in hnbr
            (hfind_uniq T₂ v hT₂ hT2_v)
            ⟨p, hp_T1, bridgeLeft_isAncestorOrEq p q⟩
            ⟨q, hq_T2, bridgeRight_isAncestorOrEq p q⟩
        · by_cases hv_in : v ∈ T₂.nodes
          · simp only [hEdges, List.mem_toFinset, List.mem_map]
            refine ⟨(v, u), ?_, Sym2.eq_swap⟩
            simp only [horizPairs, List.mem_append]; left; left
            exact case1AllM_mem trees trees T₂ T₁ v u hT₂ hv_in hnbr.symm
              (hfind_uniq T₁ u hT₁ hT1_u)
              ⟨q, hq_T2, bridgeRight_isAncestorOrEq p q⟩
              ⟨p, hp_T1, bridgeLeft_isAncestorOrEq p q⟩
          · -- Case 2: neither `u ∈ T₁.nodes` nor `v ∈ T₂.nodes`!
            obtain ⟨ν₁, ⟨hν₁_mem, hν₁_reg⟩, _⟩ := T₁.discRegion_partition hT1_u
            obtain ⟨ν₂, ⟨hν₂_mem, hν₂_reg⟩, _⟩ := T₂.discRegion_partition hT2_v
            have hdeep1 := T₁.mem_discRegion_iff_deepest.mp hν₁_reg
            have hdeep2 := T₂.mem_discRegion_iff_deepest.mp hν₂_reg
            have hcomp_of : ∀ (T : CompressedQuadtree D) (ν x pt : DiscPoint D),
                x ∉ T.nodes → x ∈ T.discRegion ν → pt ∈ T.points → DiscPoint.IsAncestorOrEq x pt →
                T.IsCompressed ν ∧ DiscPoint.IsAncestor ν x ∧
                DiscPoint.IsAncestor x (T.compChild ν) ∧
                DiscPoint.IsAncestorOrEq (T.compChild ν) pt := by
              intro T ν x pt hx_not hx_reg hpt hxpt
              have hd := T.mem_discRegion_iff_deepest.mp hx_reg
              have hνx_strict : DiscPoint.IsAncestor ν x :=
                (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hd.2.1).resolve_left
                  (fun h => hx_not (h ▸ hd.1))
              have hνpt_strict : DiscPoint.IsAncestor ν pt :=
                (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp (hd.2.1.trans hxpt)).resolve_left
                  (fun h => by
                    have l1 := hνx_strict.level_lt
                    have l2 := (DiscPoint.isAncestorOrEq_iff.mp hxpt).1
                    rw [← h] at l2; omega)
              rcases T.node_trichotomy hd.1 with ⟨ho, _, _⟩ | ⟨_, hco, _⟩ | ⟨_, _, hl⟩
              · exfalso
                obtain ⟨hlt, heq⟩ := DiscPoint.isAncestor_iff_level_lt.mp hνx_strict
                set ch := x.ancestor (ν.level - 1 - x.level).toNat
                have hch_par : ch.parent = ν := by
                  have hadd : (ν.level - x.level).toNat = (ν.level - 1 - x.level).toNat + 1 := by
                    omega
                  rw [← DiscPoint.ancestor_succ, ← hadd]; exact heq
                have hch_mem : ch ∈ T.nodes :=
                  T.children_subset_nodes_of_isOrdinary ho
                    (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr hch_par))
                have hch_ν : DiscPoint.IsAncestorOrEq ch ν :=
                  hd.2.2 ch hch_mem (DiscPoint.isAncestorOrEq_of_ancestor x _)
                have hlev := (DiscPoint.isAncestorOrEq_iff.mp hch_ν).1
                have hch_lev : ch.level = ν.level - 1 := by simp [ch]; omega
                omega
              · have hcc := T.compChild_spec hco
                have hcc_pt := hcc.2.2 pt (T.points_subset_nodes hpt) hνpt_strict
                have hnot_cc_x : ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) x := by
                  intro hcc_x
                  have hcc_ν : DiscPoint.IsAncestorOrEq (T.compChild ν) ν :=
                    hd.2.2 (T.compChild ν) (T.skeleton_subset_nodes hcc.1) hcc_x
                  have h1 := (DiscPoint.isAncestorOrEq_iff.mp hcc_ν).1
                  have h2 := hcc.2.1.level_lt
                  omega
                have hx_lt_cc : (T.compChild ν).level < x.level := by
                  by_contra hle; push Not at hle
                  apply hnot_cc_x
                  obtain ⟨lx, ex⟩ := DiscPoint.isAncestorOrEq_iff.mp hxpt
                  obtain ⟨lc, ec⟩ := DiscPoint.isAncestorOrEq_iff.mp hcc_pt
                  rw [DiscPoint.isAncestorOrEq_iff]
                  refine ⟨hle, ?_⟩
                  have hsum : (x.level - pt.level).toNat + ((T.compChild ν).level - x.level).toNat =
                      ((T.compChild ν).level - pt.level).toNat := by omega
                  rw [← hsum, DiscPoint.ancestor_add, ex] at ec
                  exact ec
                have hx_anc_cc : DiscPoint.IsAncestor x (T.compChild ν) := by
                  obtain ⟨lx, ex⟩ := DiscPoint.isAncestorOrEq_iff.mp hxpt
                  obtain ⟨lc, ec⟩ := DiscPoint.isAncestorOrEq_iff.mp hcc_pt
                  rw [DiscPoint.isAncestor_iff_level_lt]
                  refine ⟨hx_lt_cc, ?_⟩
                  have hsum : ((T.compChild ν).level - pt.level).toNat +
                      (x.level - (T.compChild ν).level).toNat = (x.level - pt.level).toNat := by
                    omega
                  rw [← hsum, DiscPoint.ancestor_add, ec] at ex
                  exact ex
                exact ⟨hco, hνx_strict, hx_anc_cc, hcc_pt⟩
              · exfalso
                exact (T.isLeaf_iff_no_descendant_nodes hd.1).mp hl
                  ⟨pt, T.points_subset_nodes hpt, hνpt_strict⟩
            obtain ⟨hco1, hν1u, hu_cc1, hcc1_p⟩ := hcomp_of T₁ ν₁ u p hu_in hν₁_reg hp_T1
              (bridgeLeft_isAncestorOrEq p q)
            obtain ⟨hco2, hν2v, hv_cc2, hcc2_q⟩ := hcomp_of T₂ ν₂ v q hv_in hν₂_reg hq_T2
              (bridgeRight_isAncestorOrEq p q)
            have hbr_eq := bridge_eq_compChild_bridge hcc1_p hcc2_q hu_cc1 hv_cc2
            -- Symmetric helper when `ν_a.level ≤ ν_b.level`
            have hcase2_dir : ∀ (Ta Tb : CompressedQuadtree D)
                (νa νb a b pa pb : DiscPoint D),
                Ta ∈ trees → Tb ∈ trees →
                Ta.IsCompressed νa → Tb.IsCompressed νb →
                a ∈ Ta.discRegion νa → b ∈ Tb.discRegion νb →
                DiscPoint.IsAncestor νa a → DiscPoint.IsAncestor νb b →
                DiscPoint.IsHorizNeighbor a b →
                DiscPoint.IsAncestorOrEq Ta.root a → DiscPoint.IsAncestorOrEq Tb.root b →
                DiscPoint.IsAncestorOrEq a pa → DiscPoint.IsAncestorOrEq b pb →
                pa ∈ Ta.points → pb ∈ Tb.points →
                DiscPoint.IsAncestor a (Ta.compChild νa) →
                bridgeLeft (Ta.compChild νa) (Tb.compChild νb) = a →
                bridgeRight (Ta.compChild νa) (Tb.compChild νb) = b →
                νa.level ≤ νb.level →
                (a, b) ∈ c2 := by
              intro Ta Tb νa νb a b pa pb hTa hTb hcoa hcob hrega hregb hνaa hνbb hab
                hTaa hTbb hapa hbpb hpa hpb ha_cca hbl_a hbr_b hlev_ab
              set wb := b.ancestor (νa.level - b.level).toNat
              have ha_lev_eq : a.level = b.level := hab.1
              have hνa_anc_a := (DiscPoint.isAncestor_iff_level_lt.mp hνaa)
              have hνb_anc_b := (DiscPoint.isAncestor_iff_level_lt.mp hνbb)
              have hhd_wb : DiscPoint.horizDist νa wb ≤ 1 := by
                rw [← hνa_anc_a.2]
                have hm : (νa.level - a.level).toNat = (νa.level - b.level).toNat := by omega
                rw [hm]
                exact horizDist_ancestor_le_one_of_horizNeighbor hab _
              have hwb_lev : wb.level = νa.level := by simp [wb]; omega
              have hwb_ne : νa ≠ wb := by
                intro heq
                -- If `wb = νa`, then `νa` is a strict ancestor of `b` (hence of `pb`), so `Ta = Tb`
                -- and `Ta.compChild νa` is an ancestor of BOTH `pa` and `pb`!
                have hνa_b : DiscPoint.IsAncestor νa b := by
                  rw [DiscPoint.isAncestor_iff_level_lt]; exact ⟨by omega, heq.symm⟩
                have hνa_pb : DiscPoint.IsAncestor νa pb := by
                  rw [DiscPoint.isAncestor_iff_level_lt]
                  have l1 := (DiscPoint.isAncestorOrEq_iff.mp hbpb).1
                  have e1 := (DiscPoint.isAncestorOrEq_iff.mp hbpb).2
                  refine ⟨by omega, ?_⟩
                  have hsum : (b.level - pb.level).toNat + (νa.level - b.level).toNat =
                      (νa.level - pb.level).toNat := by omega
                  rw [← hsum, DiscPoint.ancestor_add, e1]; exact heq.symm
                have hTa_eq_Tb : Ta = Tb := by
                  have h1 : DiscPoint.IsAncestorOrEq Ta.root pb :=
                    (Ta.nodes_sub ((Ta.isCompressed_iff νa).mp hcoa).1).trans
                      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hνa_pb))
                  have h2 : DiscPoint.IsAncestorOrEq Tb.root pb := Tb.points_sub pb hpb
                  have hreq := orthantRoots_disjoint_ancestor (htrees_spec Ta hTa).2.1
                    (htrees_spec Tb hTb).2.1 h1 h2
                  have hnd := hforest.2.1
                  have htrees_nd : trees.Nodup := List.Nodup.of_map CompressedQuadtree.root hnd
                  rw [List.nodup_map_iff_inj_on htrees_nd] at hnd
                  exact hnd Ta hTa Tb hTb hreq
                subst hTa_eq_Tb
                have hcc_pb : DiscPoint.IsAncestorOrEq (Ta.compChild νa) pb :=
                  (Ta.compChild_spec hcoa).2.2 pb (Ta.points_subset_nodes hpb) hνa_pb
                -- Both `b` and `Ta.compChild νa` are ancestors of `pb`, so `a = b`.
                have hcc_lt_b : (Ta.compChild νa).level < b.level := by
                  have := ha_cca.level_lt; omega
                have hba_eq : a = b := by
                  have h1 := (DiscPoint.isAncestor_iff_level_lt.mp ha_cca).2
                  obtain ⟨l2, e2⟩ := DiscPoint.isAncestorOrEq_iff.mp hcc_pb
                  obtain ⟨l3, e3⟩ := DiscPoint.isAncestorOrEq_iff.mp hbpb
                  have hsum : ((Ta.compChild νa).level - pb.level).toNat +
                      (b.level - (Ta.compChild νa).level).toNat = (b.level - pb.level).toNat := by
                    omega
                  rw [← hsum, DiscPoint.ancestor_add, e2] at e3
                  rw [← ha_lev_eq] at e3
                  exact h1.symm.trans e3
                exact hab.2.1 hba_eq
              have hnbr_wb : DiscPoint.IsHorizNeighbor νa wb := by
                rw [DiscPoint.isHorizNeighbor_iff_horizDist_eq_one]
                refine ⟨hwb_lev.symm, ?_⟩
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhd_wb with h0 | h1'
                · exact absurd ((DiscPoint.horizDist_eq_zero_iff hwb_lev.symm).mp h0) hwb_ne
                · exact h1'
              have hνb_wb : DiscPoint.IsAncestorOrEq νb wb := by
                rw [DiscPoint.isAncestorOrEq_iff]
                refine ⟨by omega, ?_⟩
                have hsum : (νa.level - b.level).toNat + (νb.level - νa.level).toNat =
                    (νb.level - b.level).toNat := by omega
                simp only [wb, hwb_lev]
                rw [← DiscPoint.ancestor_add, hsum, hνb_anc_b.2]
              have hνb_mem : νb ∈ Tb.nodes := ((Tb.isCompressed_iff νb).mp hcob).1
              have hTb_wb : DiscPoint.IsAncestorOrEq Tb.root wb :=
                (Tb.nodes_sub hνb_mem).trans hνb_wb
              have hwb_reg : wb ∈ Tb.discRegion νb := by
                rw [Tb.mem_discRegion_iff_deepest]
                refine ⟨hνb_mem, hνb_wb, fun μ hμ hμw => ?_⟩
                have hμb : DiscPoint.IsAncestorOrEq μ b :=
                  hμw.trans (DiscPoint.isAncestorOrEq_of_ancestor b _)
                exact (Tb.mem_discRegion_iff_deepest.mp hregb).2.2 μ hμ hμb
              have hq_wb : (Tb.cellQueryUpperM wb).ret = some νb := by
                obtain ⟨ν', hq', hν'm, hν'r⟩ := Tb.cellQueryUpperM_correct hTb_wb
                have huniq := (Tb.discRegion_partition hTb_wb).unique
                  ⟨hν'm, hν'r⟩ ⟨hνb_mem, hwb_reg⟩
                rwa [huniq] at hq'
              have hmem_c2 := case2AllM_mem trees trees Ta Tb νa νb wb hTa hcoa hnbr_wb
                (hfind_uniq Tb wb hTb hTb_wb) hq_wb hcob
                (by rw [hbl_a, hbr_b]; exact ⟨hab, hTaa, hTbb⟩)
              rwa [hbl_a, hbr_b] at hmem_c2
            rcases le_total ν₁.level ν₂.level with h12 | h21
            · simp only [hEdges, List.mem_toFinset, List.mem_map]
              refine ⟨(u, v), ?_, rfl⟩
              simp only [horizPairs, List.mem_append]; left; right
              exact hcase2_dir T₁ T₂ ν₁ ν₂ u v p q hT₁ hT₂ hco1 hco2 hν₁_reg hν₂_reg
                hν1u hν2v hnbr hT1_u hT2_v (bridgeLeft_isAncestorOrEq p q)
                (bridgeRight_isAncestorOrEq p q) hp_T1 hq_T2 hu_cc1 hbr_eq.1 hbr_eq.2 h12
            · simp only [hEdges, List.mem_toFinset, List.mem_map]
              refine ⟨(v, u), ?_, Sym2.eq_swap⟩
              simp only [horizPairs, List.mem_append]; left; right
              have hbr_swap : bridgeLeft (T₂.compChild ν₂) (T₁.compChild ν₁) = v ∧
                  bridgeRight (T₂.compChild ν₂) (T₁.compChild ν₁) = u := by
                rw [bridgeLeft_eq, bridgeRight_eq, bridgeLevel_comm]
                exact ⟨by rw [← bridgeRight_eq]; exact hbr_eq.2,
                  by rw [← bridgeLeft_eq]; exact hbr_eq.1⟩
              exact hcase2_dir T₂ T₁ ν₂ ν₁ v u q p hT₂ hT₁ hco2 hco1 hν₂_reg hν₁_reg
                hν2v hν1u hnbr.symm hT2_v hT1_u (bridgeRight_isAncestorOrEq p q)
                (bridgeLeft_isAncestorOrEq p q) hq_T2 hp_T1 hv_cc2 hbr_swap.1 hbr_swap.2 h21
      vertical_walk := hvert_walk }

/-! ### Explicit `2^{O(D)} n` size and `2^{O(D)} n log n` time bounds (`th:spanner_d1`) -/

private theorem card_flatMap_toFinset_le {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → List β) :
    (l.flatMap f).toFinset.card ≤ (l.map fun x => (f x).length).sum := by
  calc (l.flatMap f).toFinset.card ≤ (l.flatMap f).length := List.toFinset_card_le _
    _ = (l.map fun x => (f x).length).sum := List.length_flatMap

private theorem pow_helpers (D : ℕ) :
    2 ^ (D - 1) ≤ 2 ^ D ∧ 3 ^ (D - 1) ≤ 3 ^ D ∧ 1 ≤ 2 ^ (D - 1) ∧ 1 ≤ 3 ^ (D - 1) :=
  ⟨Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1),
   Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1),
   Nat.one_le_two_pow, Nat.one_le_pow _ _ (by omega)⟩

/-- Size and `TimeM ℕ` complexity bounds for `buildDiscreteSpannerM`. -/
theorem buildDiscreteSpannerM_bounds {D : ℕ} (P : Finset (DiscPoint D)) (hP : P.Nonempty) :
    let m := buildDiscreteSpannerM P hP
    let S := m.ret
    let n := P.card
    S.vertices.card ≤ 400 * 2 ^ (5 * D) * n ∧
    S.edges.card ≤ 500 * 2 ^ (5 * D) * n ∧
    m.time ≤ 20000 * 2 ^ (7 * D) * n * (Nat.clog 2 (n + 1) + 1) := by
  dsimp only
  set M := boundingLevel P
  set allRootsList := (orthantRoots D M).toList
  set trees := (buildForestAuxM P.toList allRootsList).ret
  set activeRootsList := trees.map CompressedQuadtree.root
  set c1 := (case1AllM trees trees).ret
  set c2 := (case2AllM trees trees).ret
  set rp := (rootPairsM activeRootsList activeRootsList).ret
  set horizPairs := c1 ++ c2 ++ rp
  set ep := (endpointsM horizPairs).ret
  set rawPts := P.toList ++ activeRootsList ++ ep
  set orthTrees := (buildOrthantTreesM rawPts activeRootsList).ret
  set n := P.card
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hP
  have hK : allRootsList.length = 2 ^ (D - 1) := by
    rw [Finset.length_toList, card_orthantRoots]
  have htrees_len : trees.length ≤ 2 ^ (D - 1) := by
    rw [← hK]; exact buildForestAuxM_length_le P.toList allRootsList
  have hact_len : activeRootsList.length ≤ 2 ^ (D - 1) := by
    simp only [activeRootsList, List.length_map]; exact htrees_len
  have hforest := buildForestAuxM_spec P M allRootsList (Finset.nodup_toList _)
    (fun r hr => Finset.mem_toList.mp hr)
  have hpts_le : ∀ T ∈ trees, T.points.card ≤ n := by
    intro T hT
    rw [(hforest.1 T hT).2.2.1]
    exact Finset.card_filter_le _ _
  set N := (2 ^ (D - 1) + 1) * (2 * n + 1)
  have hN_le : ∀ T ∈ trees, T.nodes.card ≤ N := fun T hT =>
    T.nodes_card_le.trans (Nat.mul_le_mul_left _ (by have := hpts_le T hT; omega))
  -- Powers shorthand: `2^(D-1) ≤ 2^D`, `3^(D-1) ≤ 2^(2D)`, `2^(D-1) + 1 ≤ 2 * 2^D`
  set A := 2 ^ D
  have hA_pos : 1 ≤ A := Nat.one_le_two_pow
  have hA4_pos : 1 ≤ A ^ 4 := Nat.one_le_pow 4 A hA_pos
  have h2D : 2 ^ (D - 1) ≤ A := (pow_helpers D).1
  have h3D : 3 ^ (D - 1) ≤ A * A := by
    calc 3 ^ (D - 1) ≤ 3 ^ D := (pow_helpers D).2.1
      _ ≤ 4 ^ D := Nat.pow_le_pow_left (by omega) D
      _ = (2 * 2) ^ D := by norm_num
      _ = A * A := by rw [Nat.mul_pow]
  have hN_bound : N ≤ 6 * A * n := by
    have h1 : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
    have h2 : 2 * n + 1 ≤ 3 * n := by omega
    calc N = (2 ^ (D - 1) + 1) * (2 * n + 1) := rfl
      _ ≤ (2 * A) * (3 * n) := Nat.mul_le_mul h1 h2
      _ = 6 * A * n := by ring
  set P4 := A ^ 4 * n
  have hP4_pos : 1 ≤ P4 := Nat.mul_pos hA4_pos hn_pos
  have hc1_len : c1.length ≤ 6 * P4 := by
    have h1 := case1AllM_length_le trees trees N hN_le
    calc c1.length ≤ trees.length * (N * 3 ^ (D - 1)) := h1
      _ ≤ A * ((6 * A * n) * (A * A)) :=
          Nat.mul_le_mul (htrees_len.trans h2D) (Nat.mul_le_mul hN_bound h3D)
      _ = 6 * P4 := by ring
  have hc2_len : c2.length ≤ 6 * P4 := by
    have h1 := case2AllM_length_le trees trees N hN_le
    calc c2.length ≤ trees.length * (N * 3 ^ (D - 1)) := h1
      _ ≤ A * ((6 * A * n) * (A * A)) :=
          Nat.mul_le_mul (htrees_len.trans h2D) (Nat.mul_le_mul hN_bound h3D)
      _ = 6 * P4 := by ring
  have hrp_len : rp.length ≤ P4 := by
    have h1 := rootPairsM_length_le activeRootsList activeRootsList
    have hA2 : A * A ≤ A ^ 4 := by
      have : A ^ 4 = (A * A) * (A * A) := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hA_pos hA_pos)
    calc rp.length ≤ activeRootsList.length * activeRootsList.length := h1
      _ ≤ A * A := Nat.mul_le_mul (hact_len.trans h2D) (hact_len.trans h2D)
      _ ≤ A ^ 4 := hA2
      _ ≤ P4 := Nat.le_mul_of_pos_right _ hn_pos
  have hhoriz_len : horizPairs.length ≤ 13 * P4 := by
    simp only [horizPairs, List.length_append]; omega
  have hep_len : ep.length ≤ 26 * P4 := by
    rw [show ep.length = 2 * horizPairs.length from endpointsM_length horizPairs]; omega
  have hraw_len : rawPts.length ≤ 28 * P4 := by
    have hP_len : P.toList.length = n := Finset.length_toList P
    have hact_le_An : activeRootsList.length ≤ P4 := by
      have : A ≤ A ^ 4 := by
        have h4 : A ^ 4 = A * A ^ 3 := by ring
        rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 A hA_pos)
      exact (hact_len.trans h2D).trans (this.trans (Nat.le_mul_of_pos_right _ hn_pos))
    have h1 : n ≤ P4 := Nat.le_mul_of_pos_left n hA4_pos
    simp only [rawPts, List.length_append, hP_len]; omega
  have hraw1 : rawPts.length + 1 ≤ 29 * P4 := by omega
  have horth_sz := buildOrthantTreesM_sum_sizes rawPts activeRootsList
  have hA5 : A ^ 5 = 2 ^ (5 * D) := by
    rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]
  have hV_card : (buildDiscreteSpannerM P hP).ret.vertices.card ≤ 400 * 2 ^ (5 * D) * n := by
    change (orthTrees.flatMap fun t => t.1.map ZOrderKey.pt).toFinset.card ≤ _
    have h1 := card_flatMap_toFinset_le orthTrees (fun t => t.1.map ZOrderKey.pt)
    have hmap : (orthTrees.map fun t => (t.1.map ZOrderKey.pt).length) =
        orthTrees.map fun t => t.1.length := by
      apply List.map_congr_left; intro t _; exact List.length_map _
    rw [hmap] at h1
    calc _ ≤ activeRootsList.length * (2 * (rawPts.length + 1)) := h1.trans horth_sz.1
      _ ≤ A * (2 * (29 * P4)) :=
          Nat.mul_le_mul (hact_len.trans h2D) (Nat.mul_le_mul_left 2 hraw1)
      _ = 58 * A ^ 5 * n := by ring
      _ ≤ 400 * A ^ 5 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 400 * 2 ^ (5 * D) * n := by rw [hA5]
  have hE_card : (buildDiscreteSpannerM P hP).ret.edges.card ≤ 500 * 2 ^ (5 * D) * n := by
    change ((horizPairs.map fun e => s(e.1, e.2)).toFinset ∪
      (orthTrees.flatMap fun t => t.2.map fun e => s(e.1, e.2)).toFinset).card ≤ _
    have hu := Finset.card_union_le (horizPairs.map fun e => s(e.1, e.2)).toFinset
      (orthTrees.flatMap fun t => t.2.map fun e => s(e.1, e.2)).toFinset
    have h1 : (horizPairs.map fun e => s(e.1, e.2)).toFinset.card ≤ 13 * P4 :=
      (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hhoriz_len)
    have h1' : 13 * P4 ≤ 13 * A ^ 5 * n := by
      have : A ^ 4 ≤ A ^ 5 := by
        have h5 : A ^ 5 = A ^ 4 * A := by ring
        rw [h5]; exact Nat.le_mul_of_pos_right _ hA_pos
      calc 13 * P4 = 13 * A ^ 4 * n := by ring
        _ ≤ 13 * A ^ 5 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13 this)
    have h2 := card_flatMap_toFinset_le orthTrees (fun t => t.2.map fun e => s(e.1, e.2))
    have hmap : (orthTrees.map fun t => (t.2.map fun e => s(e.1, e.2)).length) =
        orthTrees.map fun t => t.2.length := by
      apply List.map_congr_left; intro t _; exact List.length_map _
    rw [hmap] at h2
    have h2' : (orthTrees.flatMap fun t => t.2.map fun e => s(e.1, e.2)).toFinset.card ≤
        58 * A ^ 5 * n := by
      calc _ ≤ activeRootsList.length * (2 * (rawPts.length + 1)) := h2.trans horth_sz.2
        _ ≤ A * (2 * (29 * P4)) :=
            Nat.mul_le_mul (hact_len.trans h2D) (Nat.mul_le_mul_left 2 hraw1)
        _ = 58 * A ^ 5 * n := by ring
    have hsum : 13 * A ^ 5 * n + 58 * A ^ 5 * n = 71 * A ^ 5 * n := by ring
    have hle : 71 * A ^ 5 * n ≤ 500 * 2 ^ (5 * D) * n := by
      rw [← hA5]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  -- Time bound
  set L0 := Nat.clog 2 (n + 1) + 1
  have hL0_pos : 1 ≤ L0 := by omega
  have hD_le_A : D ≤ A := Nat.lt_two_pow_self.le
  have hclog_n2 : Nat.clog 2 (n + 2) ≤ L0 + 1 := by
    have h1 : n + 2 ≤ 2 * (n + 1) := by omega
    have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add 2 (n + 1))
    have h3 : Nat.clog 2 2 = 1 := by decide
    omega
  set L := 6 * D + L0 + 10
  have hL_le : L ≤ 20 * A * L0 := by
    set AL0 := A * L0
    have hAL0_pos : 1 ≤ AL0 := Nat.mul_pos hA_pos hL0_pos
    have h1 : 6 * D ≤ 6 * AL0 := by
      calc 6 * D ≤ 6 * A := Nat.mul_le_mul_left 6 hD_le_A
        _ ≤ 6 * A * L0 := Nat.le_mul_of_pos_right _ hL0_pos
        _ = 6 * AL0 := by ring
    have h2 : L0 ≤ AL0 := Nat.le_mul_of_pos_left L0 hA_pos
    have h20 : 20 * A * L0 = 20 * AL0 := by ring
    omega
  have hlogN : ∀ T ∈ trees, Nat.clog 2 (T.nodes.card + 1) ≤ L := by
    intro T hT
    have hsz : T.nodes.card + 1 ≤ 8 * A * (n + 1) := by
      have h1 := (hN_le T hT).trans hN_bound
      have h2 : 1 ≤ A := hA_pos
      calc T.nodes.card + 1 ≤ 6 * A * n + 1 := by omega
        _ ≤ 8 * A * (n + 1) := by nlinarith
    have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (8 * A) (n + 1))
    have h2 := clog2_mul_le_add 8 A
    have h8 : Nat.clog 2 8 = 3 := by decide
    have hAlog : Nat.clog 2 A = D := Nat.clog_pow 2 D one_lt_two
    omega
  have hlog_raw : Nat.clog 2 (rawPts.length + 2) + 2 ≤ L := by
    have hsz : rawPts.length + 2 ≤ 32 * A ^ 4 * (n + 1) := by
      have hraw' : rawPts.length ≤ 28 * A ^ 4 * n := by simpa [P4, Nat.mul_assoc] using hraw_len
      nlinarith [hraw', hA4_pos]
    have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (32 * A ^ 4) (n + 1))
    have h2 := clog2_mul_le_add 32 (A ^ 4)
    have h32 : Nat.clog 2 32 = 5 := by decide
    have hA4 : Nat.clog 2 (A ^ 4) = 4 * D := by
      rw [show A ^ 4 = 2 ^ (4 * D) from by rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]]
      exact Nat.clog_pow 2 (4 * D) one_lt_two
    omega
  have htime : (buildDiscreteSpannerM P hP).time ≤ 20000 * 2 ^ (7 * D) * n * L0 := by
    unfold buildDiscreteSpannerM buildDiscreteSpannerRawM
    simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
    -- Bound each of the 6 stages by `C_i * A^6 * n * L`!
    set U := A ^ 6 * n * L
    have hU_le : U ≤ 20 * 2 ^ (7 * D) * n * L0 := by
      have h7 : A ^ 6 * A = 2 ^ (7 * D) := by
        calc A ^ 6 * A = A ^ 7 := by ring
          _ = 2 ^ (7 * D) := by rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]
      calc U = A ^ 6 * n * L := rfl
        _ ≤ A ^ 6 * n * (20 * A * L0) := Nat.mul_le_mul_left _ hL_le
        _ = 20 * (A ^ 6 * A) * n * L0 := by ring
        _ = 20 * 2 ^ (7 * D) * n * L0 := by rw [h7]
    have hA_pow : ∀ k ≤ 6, A ^ k ≤ A ^ 6 := fun k hk =>
      Nat.pow_le_pow_right hA_pos hk
    have hL_ge : 1 ≤ L := by omega
    have ht1 : (buildForestAuxM P.toList allRootsList).time ≤ 50 * U := by
      have h := buildForestAuxM_time P allRootsList
      rw [hK] at h
      change (buildForestAuxM P.toList allRootsList).time ≤ 2 ^ (D - 1) * n +
        2 ^ (D - 1) * (12 * (2 ^ (D - 1) + 1) * (n + 1) * (D + Nat.clog 2 (n + 2) + 4)) at h
      have h1 : 2 ^ (D - 1) * n ≤ U := by
        have : A ≤ A ^ 6 := by simpa using hA_pow 1 (by omega)
        calc 2 ^ (D - 1) * n ≤ A * n := Nat.mul_le_mul_right n h2D
          _ ≤ A ^ 6 * n := Nat.mul_le_mul_right n this
          _ ≤ U := Nat.le_mul_of_pos_right _ hL_ge
      have h2 : 2 ^ (D - 1) * (12 * (2 ^ (D - 1) + 1) * (n + 1) *
          (D + Nat.clog 2 (n + 2) + 4)) ≤ 48 * U := by
        have ha : 2 ^ (D - 1) + 1 ≤ 2 * A := by omega
        have hb : n + 1 ≤ 2 * n := by omega
        have hc : D + Nat.clog 2 (n + 2) + 4 ≤ L := by omega
        have hA2 : A ^ 2 ≤ A ^ 6 := hA_pow 2 (by omega)
        calc _ ≤ A * (12 * (2 * A) * (2 * n) * L) :=
              Nat.mul_le_mul h2D (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 12 ha) hb) hc)
          _ = 48 * A ^ 2 * n * L := by ring
          _ ≤ 48 * A ^ 6 * n * L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hA2))
          _ = 48 * U := by ring
      omega
    have ht2 : (case1AllM trees trees).time ≤ 18 * U := by
      have h := case1AllM_time trees trees n N hpts_le (fun _ hx => hx) hN_le
      have htr : trees.length + 2 * Nat.clog 2 (n + 1) ≤ 3 * A * L := by
        set AL := A * L
        have h1 : trees.length ≤ AL :=
          (htrees_len.trans h2D).trans (Nat.le_mul_of_pos_right _ hL_ge)
        have h2 : Nat.clog 2 (n + 1) ≤ AL :=
          (show Nat.clog 2 (n + 1) ≤ L by omega).trans (Nat.le_mul_of_pos_left L hA_pos)
        have h3 : 3 * A * L = 3 * AL := by ring
        omega
      have hA5' : A ^ 5 ≤ A ^ 6 := hA_pow 5 (by omega)
      calc _ ≤ A * ((6 * A * n) * ((A * A) * (3 * A * L))) :=
            h.trans (Nat.mul_le_mul (htrees_len.trans h2D)
              (Nat.mul_le_mul hN_bound (Nat.mul_le_mul h3D htr)))
        _ = 18 * A ^ 5 * n * L := by ring
        _ ≤ 18 * A ^ 6 * n * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 hA5'))
        _ = 18 * U := by ring
    have ht3 : (case2AllM trees trees).time ≤ 60 * U := by
      have h := case2AllM_time trees trees n N L hpts_le hlogN (by omega) (fun _ hx => hx) hN_le
      have hinner : 2 ^ (D - 1) * L + L +
          3 ^ (D - 1) * (trees.length + (2 ^ (D - 1) + 3) * L + 2) ≤ 9 * A ^ 3 * L := by
        set AL := A * L
        set A3L := A ^ 3 * L
        have hAL_pos : 1 ≤ AL := Nat.mul_pos hA_pos hL_ge
        have h1 : 2 ^ (D - 1) * L ≤ AL := Nat.mul_le_mul_right L h2D
        have h2 : trees.length + (2 ^ (D - 1) + 3) * L + 2 ≤ 7 * AL := by
          have ht : trees.length ≤ AL :=
            (htrees_len.trans h2D).trans (Nat.le_mul_of_pos_right _ hL_ge)
          have h2a : (2 ^ (D - 1) + 3) * L ≤ 4 * AL := by
            have : (2 ^ (D - 1) + 3) * L ≤ (4 * A) * L := Nat.mul_le_mul_right L (by omega)
            linarith [show (4 * A) * L = 4 * AL by ring]
          omega
        have h3 : 3 ^ (D - 1) * (trees.length + (2 ^ (D - 1) + 3) * L + 2) ≤ 7 * A3L := by
          calc _ ≤ (A * A) * (7 * AL) := Nat.mul_le_mul h3D h2
            _ = 7 * A3L := by ring
        have hAL : AL ≤ A3L :=
          Nat.mul_le_mul_right L (by simpa using Nat.pow_le_pow_right hA_pos (show 1 ≤ 3 by omega))
        have hL' : L ≤ A3L := Nat.le_mul_of_pos_left L (Nat.one_le_pow 3 A hA_pos)
        have h9 : 9 * A ^ 3 * L = 9 * A3L := by ring
        omega
      have hA5' : A ^ 5 ≤ A ^ 6 := hA_pow 5 (by omega)
      calc _ ≤ A * ((6 * A * n) * (9 * A ^ 3 * L)) :=
            h.trans (Nat.mul_le_mul (htrees_len.trans h2D) (Nat.mul_le_mul hN_bound hinner))
        _ = 54 * A ^ 5 * n * L := by ring
        _ ≤ 54 * A ^ 6 * n * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 54 hA5'))
        _ ≤ 60 * U := by
            have : 54 * A ^ 6 * n * L = 54 * U := by ring
            omega
    have ht4 : (rootPairsM activeRootsList activeRootsList).time ≤ U := by
      have h := rootPairsM_time activeRootsList activeRootsList
      have hA2 : A ^ 2 ≤ A ^ 6 := hA_pow 2 (by omega)
      calc _ ≤ A * A := h.trans (Nat.mul_le_mul (hact_len.trans h2D) (hact_len.trans h2D))
        _ = A ^ 2 := by ring
        _ ≤ A ^ 6 := hA2
        _ ≤ A ^ 6 * n := Nat.le_mul_of_pos_right _ hn_pos
        _ ≤ U := Nat.le_mul_of_pos_right _ hL_ge
    have ht5 : (endpointsM horizPairs).time ≤ 26 * U := by
      rw [endpointsM_time]
      have hA4 : A ^ 4 ≤ A ^ 6 := hA_pow 4 (by omega)
      calc 2 * horizPairs.length ≤ 2 * (13 * P4) := Nat.mul_le_mul_left 2 hhoriz_len
        _ = 26 * A ^ 4 * n := by ring
        _ ≤ 26 * A ^ 6 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 26 hA4)
        _ ≤ 26 * U := by
            have : 26 * U = (26 * A ^ 6 * n) * L := by ring
            rw [this]; exact Nat.le_mul_of_pos_right _ hL_ge
    have ht6 : (buildOrthantTreesM rawPts activeRootsList).time ≤ 400 * U := by
      have h := buildOrthantTreesM_time rawPts activeRootsList
      have h1 : rawPts.length ≤ 28 * A ^ 4 * n * L := by
        calc rawPts.length ≤ 28 * P4 := hraw_len
          _ = 28 * A ^ 4 * n := by ring
          _ ≤ 28 * A ^ 4 * n * L := Nat.le_mul_of_pos_right _ hL_ge
      have h2 : 12 * (rawPts.length + 1) * (Nat.clog 2 (rawPts.length + 2) + 2) ≤
          348 * A ^ 4 * n * L := by
        calc _ ≤ 12 * (29 * P4) * L := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hraw1) hlog_raw
          _ = 348 * A ^ 4 * n * L := by ring
      have hA5' : A ^ 5 ≤ A ^ 6 := hA_pow 5 (by omega)
      calc _ ≤ A * (28 * A ^ 4 * n * L + 348 * A ^ 4 * n * L) :=
            h.trans (Nat.mul_le_mul (hact_len.trans h2D) (Nat.add_le_add h1 h2))
        _ = 376 * A ^ 5 * n * L := by ring
        _ ≤ 376 * A ^ 6 * n * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 376 hA5'))
        _ ≤ 400 * U := by
            have : 376 * A ^ 6 * n * L = 376 * U := by ring
            omega
    have htot : 555 * U ≤ 20000 * 2 ^ (7 * D) * n * L0 := by
      calc 555 * U ≤ 555 * (20 * 2 ^ (7 * D) * n * L0) := Nat.mul_le_mul_left 555 hU_le
        _ = 11100 * 2 ^ (7 * D) * n * L0 := by ring
        _ ≤ 20000 * 2 ^ (7 * D) * n * L0 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    change (buildForestAuxM P.toList allRootsList).time +
      ((case1AllM trees trees).time + ((case2AllM trees trees).time +
      ((rootPairsM activeRootsList activeRootsList).time +
      ((endpointsM horizPairs).time + (buildOrthantTreesM rawPts activeRootsList).time)))) ≤ _
    omega
  exact ⟨hV_card, hE_card, htime⟩

/-- **Theorem `th:spanner_d1` (`main.tex:946-953`)**: for any finite nonempty subset
`P ⊆ 𝔹^D` of size `n = P.card`, `buildDiscreteSpannerM P hP` constructs in `2^{O(D)} n log n`
ticks a 2-additive spanner `S` embedded in `𝔹^D` with `2^{O(D)} n` vertices and edges, where
every edge `uv` has weight `d1 u v`, and every pair `p, q ∈ P` is connected by a path of length
`d2 p q` satisfying `d1 p q ≤ d2 p q ≤ d1 p q + 2` (hence `d1 p q ≤ d_S(p, q) ≤ d1 p q + 2`). -/
theorem discrete_two_additive_spanner {D : ℕ} (P : Finset (DiscPoint D)) (hP : P.Nonempty) :
    let m := buildDiscreteSpannerM P hP
    let S := m.ret
    S.vertices.card ≤ 400 * 2 ^ (5 * D) * P.card ∧
    S.edges.card ≤ 500 * 2 ^ (5 * D) * P.card ∧
    m.time ≤ 20000 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) ∧
    (∀ u v : { x : DiscPoint D // x ∈ S.vertices },
      S.weightedGraph.graph.Adj u v → S.weightedGraph.weight s(u, v) = (d1 u.1 v.1 : ℝ)) ∧
    (∀ p ∈ P, ∀ q ∈ P,
      ∃ hp : p ∈ S.vertices, ∃ hq : q ∈ S.vertices,
        (∃ w : S.weightedGraph.graph.Walk ⟨p, hp⟩ ⟨q, hq⟩,
          SimpleGraph.walkLength S.weightedGraph.weight w = (d2 p q : ℝ)) ∧
        (d1 p q : ℝ) ≤ (d2 p q : ℝ) ∧ (d2 p q : ℝ) ≤ (d1 p q : ℝ) + 2 ∧
        (d1 p q : ℝ) ≤ SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight
          ⟨p, hp⟩ ⟨q, hq⟩ ∧
        SimpleGraph.vertexDist S.weightedGraph.graph S.weightedGraph.weight
          ⟨p, hp⟩ ⟨q, hq⟩ ≤ (d1 p q : ℝ) + 2) := by
  dsimp only
  obtain ⟨hV, hE, hT⟩ := buildDiscreteSpannerM_bounds P hP
  set S := (buildDiscreteSpannerM P hP).ret
  refine ⟨hV, hE, hT, S.weight_eq, fun p hp q hq => ?_⟩
  obtain ⟨⟨w, hw, _, _⟩, hlo, hhi⟩ := discreteSpanner_path_bounds S hp hq
  have hdisc := d1_le_d2_le_d1_add_two p q
  exact ⟨S.points_subset hp, S.points_subset hq, ⟨w, hw⟩,
    by exact_mod_cast hdisc.1, by exact_mod_cast hdisc.2, hlo, hhi⟩

end Papers.arxiv_2402_14604
