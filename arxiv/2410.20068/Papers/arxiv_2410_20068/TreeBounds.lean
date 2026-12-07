module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v2), https://arxiv.org/abs/2410.20068v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2410_20068.WalkAnalysis

/-!
# Locally Rooted Tree Variance Upper Bounds (Propositions 1 and 1')

This module formalizes the locally rooted tree variance upper bounds of Section 4.1 and Appendices
C.1 and D of Chen, Schmidt-Hieber, Donnat, and Klopp (`arXiv:2410.20068v2`): when the subgraph
`G.closedBallGraph i L` induced on the $L$-hop closed ball $\mathcal{N}^L(i)$ is a tree and every
vertex in $\mathcal{N}^L(i)$ has degree $d$ in $G$, both $\mathbb{E}[(S^L \bm{\varepsilon})_i^2]$
and $\mathbb{E}[(T^L \bm{\varepsilon})_i^2]$ satisfy the exponential upper bound
$4 (d + 1)^{-L} (L + 1) 3^{2L}$.

## Main declarations

- `Papers.arxiv_2410_20068.walkWeightS_eq_of_isLocallyRootedTree`: on a locally rooted tree of
  degree $d$, every length-$L$ augmented walk from $i$ has weight $(d + 1)^{-L}$.
- `Papers.arxiv_2410_20068.graphSageOp_pow_apply_of_isLocallyRootedTree`: entry formula
  $(S^L)_{ij} = |\mathcal{P}_L(i \to j)| (d + 1)^{-L}$.
- `Papers.arxiv_2410_20068.gcnOp_pow_apply_eq_graphSageOp_pow_apply_of_isLocallyRootedTree`:
  entrywise agreement $(T^L)_{ij} = (S^L)_{ij}$ on a locally rooted tree.
- `Papers.arxiv_2410_20068.prop_tree_structure`: Proposition 1 upper bound
  $\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \le 4 (d + 1)^{-L} (L + 1) 3^{2L}$.
- `Papers.arxiv_2410_20068.prop_tree_structure_gcn`: Proposition 1' upper bound
  $\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \le 4 (d + 1)^{-L} (L + 1) 3^{2L}$.

## Source correspondence

- Proposition 1 (`\label{tree-structure}`, `camera-ready.tex:256-260`, `529-571`) ->
  `walkWeightS_eq_of_isLocallyRootedTree`, `graphSageOp_pow_apply_of_isLocallyRootedTree`,
  `prop_tree_structure`
- Proposition 1' (`customthm{1'}`, `camera-ready.tex:601-618`) ->
  `gcnOp_pow_apply_eq_graphSageOp_pow_apply_of_isLocallyRootedTree`, `prop_tree_structure_gcn`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory SimpleGraph

/-! ## Generic Rooted Tree Walk Helpers -/

section GenericRootedTree

private noncomputable def treePathToRoot {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) : T.Walk v root :=
  (hT.existsUnique_path v root).choose

private lemma treePathToRoot_isPath {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) : (treePathToRoot hT root v).IsPath :=
  (hT.existsUnique_path v root).choose_spec.1

private lemma treePathToRoot_unique {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) (p : T.Walk v root) (hp : p.IsPath) :
    p = treePathToRoot hT root v :=
  (hT.existsUnique_path v root).choose_spec.2 p hp

private noncomputable def treeDistToRoot {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) : ℕ :=
  (treePathToRoot hT root v).length

private noncomputable def treeParent {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) : W :=
  (treePathToRoot hT root v).snd

private lemma treePathToRoot_root {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root : W) :
    treePathToRoot hT root root = Walk.nil :=
  (treePathToRoot_unique hT root root Walk.nil Walk.IsPath.nil).symm

private lemma treeDistToRoot_eq_zero_iff {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) :
    treeDistToRoot hT root v = 0 ↔ v = root := by
  constructor
  · intro h0
    exact Walk.eq_of_length_eq_zero h0
  · rintro rfl
    simp [treeDistToRoot, treePathToRoot_root]

private lemma treePathToRoot_cons_of_adj_of_le {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root : W) {u v : W} (hadj : T.Adj u v)
    (hle : treeDistToRoot hT root u ≤ treeDistToRoot hT root v) :
    treePathToRoot hT root v = Walk.cons hadj.symm (treePathToRoot hT root u) := by
  classical
  symm
  refine treePathToRoot_unique hT root v _ ?_
  rw [Walk.cons_isPath_iff]
  refine ⟨treePathToRoot_isPath hT root u, fun hv ↦ ?_⟩
  let p₁ := (treePathToRoot hT root u).takeUntil v hv
  let p₂ := (treePathToRoot hT root u).dropUntil v hv
  have hp₂ : p₂ = treePathToRoot hT root v :=
    treePathToRoot_unique hT root v p₂ ((treePathToRoot_isPath hT root u).dropUntil hv)
  have hlen : p₁.length + p₂.length = treeDistToRoot hT root u := by
    have hspec := congrArg Walk.length ((treePathToRoot hT root u).take_spec hv)
    rw [Walk.length_append] at hspec
    exact hspec
  have hp₁_pos : 0 < p₁.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hadj.ne (Walk.eq_of_length_eq_zero h0)
  rw [hp₂] at hlen
  dsimp [treeDistToRoot] at hle hlen
  omega

private lemma treeAdj_dichotomy {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root : W) {u v : W} (hadj : T.Adj u v) :
    (treeDistToRoot hT root v = treeDistToRoot hT root u + 1 ∧ u = treeParent hT root v) ∨
      (treeDistToRoot hT root u = treeDistToRoot hT root v + 1 ∧ v = treeParent hT root u) := by
  rcases le_total (treeDistToRoot hT root u) (treeDistToRoot hT root v) with hle | hle
  · left
    have hcons := treePathToRoot_cons_of_adj_of_le hT root hadj hle
    refine ⟨?_, ?_⟩
    · have hlen := congrArg Walk.length hcons
      simpa [treeDistToRoot] using hlen
    · have hsnd := congrArg Walk.snd hcons
      simpa [treeParent] using hsnd.symm
  · right
    have hcons := treePathToRoot_cons_of_adj_of_le hT root hadj.symm hle
    refine ⟨?_, ?_⟩
    · have hlen := congrArg Walk.length hcons
      simpa [treeDistToRoot] using hlen
    · have hsnd := congrArg Walk.snd hcons
      simpa [treeParent] using hsnd.symm

private lemma treeParent_adj_and_dist {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) {r : ℕ} (hr : treeDistToRoot hT root v = r + 1) :
    T.Adj (treeParent hT root v) v ∧ treeDistToRoot hT root (treeParent hT root v) = r := by
  have hnotnil : ¬(treePathToRoot hT root v).Nil := by
    rw [Walk.not_nil_iff_lt_length]
    change 0 < treeDistToRoot hT root v
    omega
  have hadj : T.Adj v (treeParent hT root v) :=
    (treePathToRoot hT root v).adj_snd hnotnil
  rcases treeAdj_dichotomy hT root hadj with ⟨h1, _⟩ | ⟨h2, _⟩
  · exfalso
    have htail : (treePathToRoot hT root v).tail.IsPath := (treePathToRoot_isPath hT root v).tail
    have huniq := treePathToRoot_unique hT root (treeParent hT root v)
      (treePathToRoot hT root v).tail htail
    have hlen := (treePathToRoot hT root v).length_tail_add_one hnotnil
    rw [huniq] at hlen
    change treeDistToRoot hT root (treeParent hT root v) + 1 = treeDistToRoot hT root v at hlen
    omega
  · exact ⟨hadj.symm, by omega⟩

private lemma treeDistToRoot_treeParent_le_add_one {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (root v : W) :
    treeDistToRoot hT root (treeParent hT root v) ≤ treeDistToRoot hT root v ∧
      treeDistToRoot hT root v ≤ treeDistToRoot hT root (treeParent hT root v) + 1 := by
  rcases Nat.eq_zero_or_pos (treeDistToRoot hT root v) with h0 | hpos
  · have hv : v = root := (treeDistToRoot_eq_zero_iff hT root v).mp h0
    subst v
    have hp : treeParent hT root root = root := by
      simp [treeParent, treePathToRoot_root]
    rw [hp]
    omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
    rcases treeParent_adj_and_dist hT root v hr with ⟨_, hdist⟩
    omega

end GenericRootedTree

/-! ## Locally Rooted Tree Variance Upper Bounds (Propositions 1 and 1') -/

section LocallyRootedTree

variable {V : Type*} {G : SimpleGraph V} {Ω : Type*}

/-- On a locally rooted tree of degree $d$ around node $i$ at depth $L$, every length-$L$ augmented
walk starting at $i$ has GraphSAGE weight $(d + 1)^{-L}$. -/
theorem walkWeightS_eq_of_isLocallyRootedTree [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i j : V} {d : ℕ}
    (htree : IsLocallyRootedTree G L i d) {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) :
    walkWeightS G w = (((d : ℝ) + 1)⁻¹) ^ L := by
  rw [walkWeightS_def]
  have hcongr : ∀ t : Fin L,
      ((G.degree (w t.castSucc) : ℝ) + 1)⁻¹ = ((d : ℝ) + 1)⁻¹ := by
    intro t
    have hmem : w t.castSucc ∈ G.closedBallFinset i L :=
      closedBallFinset_mono (Nat.le_of_lt t.isLt)
        (mem_closedBallFinset_of_isAugWalk G hw t.castSucc)
    rw [htree.degree_eq (w t.castSucc) hmem]
  simp [hcongr]

/-- On a locally rooted tree of degree $d$ around node $i$ at depth $L$, the $(i, j)$ entry of $S^L$
equals $|\mathcal{P}_L(i \to j)| (d + 1)^{-L}$. -/
theorem graphSageOp_pow_apply_of_isLocallyRootedTree [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {L : ℕ} {i : V} {d : ℕ}
    (htree : IsLocallyRootedTree G L i d) (j : V) :
    (graphSageOp G ^ L) i j =
      ((augWalkFinset G L i j).card : ℝ) * (((d : ℝ) + 1)⁻¹) ^ L := by
  rw [graphSageOp_pow_eq_sum_augWalkFinset]
  have hcongr : ∀ w ∈ augWalkFinset G L i j,
      walkWeightS G w = (((d : ℝ) + 1)⁻¹) ^ L := by
    intro w hw
    exact walkWeightS_eq_of_isLocallyRootedTree htree ((mem_augWalkFinset_iff G).mp hw)
  rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]

/-- On a locally rooted tree of degree $d$ around node $i$ at depth $L$, the $i$-th rows of $T^L$
and $S^L$ agree entrywise (`camera-ready.tex:610-614`). -/
theorem gcnOp_pow_apply_eq_graphSageOp_pow_apply_of_isLocallyRootedTree [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {L : ℕ} {i : V} {d : ℕ}
    (htree : IsLocallyRootedTree G L i d) (j : V) :
    (gcnOp G ^ L) i j = (graphSageOp G ^ L) i j := by
  rw [gcnOp_pow_apply]
  by_cases hj : j ∈ G.closedBallFinset i L
  · have hi : i ∈ G.closedBallFinset i L := G.self_mem_closedBallFinset i L
    rw [htree.degree_eq i hi, htree.degree_eq j hj,
      div_self (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_mul]
  · rw [graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset G hj, mul_zero]

private lemma card_treeChildren_le [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {d : ℕ} [Fintype (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (htree : IsLocallyRootedTree G L i d) (u : G.closedBallSet i L) :
    (univ.filter (fun v : G.closedBallSet i L ↦
      (G.closedBallGraph i L).Adj u v)).card ≤ d := by
  classical
  have hu_fin : u.1 ∈ G.closedBallFinset i L :=
    (mem_closedBallFinset_iff_mem_closedBallSet G).mpr u.2
  rw [← htree.degree_eq u.1 hu_fin, ← G.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun v : G.closedBallSet i L ↦ v.1) ?_ ?_
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and, closedBallGraph_adj] at hv
    exact (G.mem_neighborFinset u.1 v.1).mpr hv
  · intro x _ y _ hxy
    exact Subtype.ext hxy

private lemma card_treeDistToRoot_eq_le [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {d : ℕ} [Fintype (G.closedBallSet i L)]
    (htree : IsLocallyRootedTree G L i d) :
    ∀ r : ℕ,
      (univ.filter (fun v : G.closedBallSet i L ↦
        treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) v = r)).card ≤ d ^ r
  | 0 => by
    have hsub :
        univ.filter (fun v : G.closedBallSet i L ↦
          treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) v = 0) ⊆
          {G.closedBallRoot i L} := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact mem_singleton.mpr
        ((treeDistToRoot_eq_zero_iff htree.isTree_induce (G.closedBallRoot i L) v).mp hv)
    exact (card_le_card hsub).trans (by simp)
  | r + 1 => by
    classical
    let r0 := G.closedBallRoot i L
    let Sr := univ.filter (fun u : G.closedBallSet i L ↦
      treeDistToRoot htree.isTree_induce r0 u = r)
    let Sr1 := univ.filter (fun v : G.closedBallSet i L ↦
      treeDistToRoot htree.isTree_induce r0 v = r + 1)
    have hsub : Sr1 ⊆ Sr.biUnion (fun u ↦
        univ.filter (fun v : G.closedBallSet i L ↦
          (G.closedBallGraph i L).Adj u v)) := by
      intro v hv
      simp only [Sr1, mem_filter, mem_univ, true_and] at hv
      rcases treeParent_adj_and_dist htree.isTree_induce r0 v hv with ⟨hadj, hdist⟩
      rw [mem_biUnion]
      refine ⟨treeParent htree.isTree_induce r0 v, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hdist⟩
      · exact mem_filter.mpr ⟨mem_univ _, hadj⟩
    calc
      Sr1.card ≤ (Sr.biUnion (fun u ↦
          univ.filter (fun v : G.closedBallSet i L ↦
            (G.closedBallGraph i L).Adj u v))).card :=
        card_le_card hsub
      _ ≤ ∑ u ∈ Sr,
          (univ.filter (fun v : G.closedBallSet i L ↦
            (G.closedBallGraph i L).Adj u v)).card :=
        card_biUnion_le
      _ ≤ ∑ _u ∈ Sr, d := sum_le_sum fun u _ ↦ card_treeChildren_le htree u
      _ = Sr.card * d := by simp [mul_comm]
      _ ≤ d ^ r * d := Nat.mul_le_mul_right d (card_treeDistToRoot_eq_le htree r)
      _ = d ^ (r + 1) := by rw [pow_succ]

private noncomputable def treeAugWalkFinset (G : SimpleGraph V) (L m : ℕ) (i : V)
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (j : G.closedBallSet i L) : Finset (Fin (m + 1) → G.closedBallSet i L) :=
  augWalkFinset (G.closedBallGraph i L) m (G.closedBallRoot i L) j

private noncomputable def liftTreeWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : ℕ) (i : V) (j : G.closedBallSet i L)
    (w : Fin (L + 1) → V) : Fin (L + 1) → G.closedBallSet i L :=
  fun t ↦
    if hw : w ∈ augWalkFinset G L i j.1 then
      ⟨w t, (mem_closedBallFinset_iff_mem_closedBallSet G).mp
        (closedBallFinset_mono (Nat.le_of_lt_succ t.isLt)
          (mem_closedBallFinset_of_isAugWalk G ((mem_augWalkFinset_iff G).mp hw) t))⟩
    else G.closedBallRoot i L

private lemma liftTreeWalk_apply_of_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {j : G.closedBallSet i L}
    {w : Fin (L + 1) → V} (hw : w ∈ augWalkFinset G L i j.1) (t : Fin (L + 1)) :
    (liftTreeWalk G L i j w t).1 = w t := by
  dsimp [liftTreeWalk]
  simp only [hw, ↓reduceDIte]

private lemma card_augWalkFinset_le_treeAugWalkFinset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : ℕ) (i : V)
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (j : G.closedBallSet i L) :
    (augWalkFinset G L i j.1).card ≤ (treeAugWalkFinset G L L i j).card := by
  refine card_le_card_of_injOn (liftTreeWalk G L i j) ?_ ?_
  · intro w hw
    simp only [mem_coe] at hw
    have hw' : IsAugWalk G i j.1 w := (mem_augWalkFinset_iff G).mp hw
    rw [mem_coe, treeAugWalkFinset, mem_augWalkFinset_iff, isAugWalk_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext
      rw [liftTreeWalk_apply_of_mem hw, hw'.start G, closedBallRoot_val]
    · ext
      rw [liftTreeWalk_apply_of_mem hw, hw'.finish G]
    · intro t
      rcases hw'.step G t with hEq | hAdj
      · left
        ext
        rw [liftTreeWalk_apply_of_mem hw, liftTreeWalk_apply_of_mem hw, hEq]
      · right
        rw [closedBallGraph_adj, liftTreeWalk_apply_of_mem hw, liftTreeWalk_apply_of_mem hw]
        exact hAdj
  · intro w₁ hw₁ w₂ hw₂ hEq
    simp only [mem_coe] at hw₁ hw₂
    funext t
    have ht := congrArg Subtype.val (congrFun hEq t)
    rwa [liftTreeWalk_apply_of_mem hw₁, liftTreeWalk_apply_of_mem hw₂] at ht

private lemma card_treeAugWalkFinset_zero (L : ℕ) (i : V)
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (j : G.closedBallSet i L) :
    (treeAugWalkFinset G L 0 i j).card = if j = G.closedBallRoot i L then 1 else 0 := by
  split_ifs with hj
  · subst hj
    have hEq :
        treeAugWalkFinset G L 0 i (G.closedBallRoot i L) = {fun _ ↦ G.closedBallRoot i L} := by
      ext w
      rw [treeAugWalkFinset, mem_augWalkFinset_iff, isAugWalk_zero_iff, mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩
        rfl
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [hEq, card_singleton]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rw [treeAugWalkFinset, mem_augWalkFinset_iff, isAugWalk_zero_iff] at hw
    exact hj hw.1.symm

private lemma card_treeAugWalkFinset_succ_le (L m : ℕ) (i : V)
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (j : G.closedBallSet i L) :
    (treeAugWalkFinset G L (m + 1) i j).card ≤
      ∑ u ∈ univ.filter
          (fun u : G.closedBallSet i L ↦ u = j ∨ (G.closedBallGraph i L).Adj u j),
        (treeAugWalkFinset G L m i u).card := by
  let N := univ.filter
    (fun u : G.closedBallSet i L ↦ u = j ∨ (G.closedBallGraph i L).Adj u j)
  have hinj :
      (treeAugWalkFinset G L (m + 1) i j).card ≤
        (N.biUnion (fun u ↦ treeAugWalkFinset G L m i u)).card := by
    refine card_le_card_of_injOn (fun w ↦ initWalk w) ?_ ?_
    · intro w hw
      simp only [mem_coe, treeAugWalkFinset, mem_augWalkFinset_iff] at hw
      rcases isAugWalk_initWalk (G.closedBallGraph i L) hw with ⟨hinit, huj⟩
      rw [SimpleGraph.withLoops_adj] at huj
      rw [mem_coe, mem_biUnion]
      refine ⟨w (Fin.last m).castSucc, ?_, ?_⟩
      · simp only [N, mem_filter, mem_univ, true_and]
        exact huj.imp (fun h ↦ h.1) id
      · exact (mem_augWalkFinset_iff (G.closedBallGraph i L)).mpr hinit
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [mem_coe, treeAugWalkFinset, mem_augWalkFinset_iff] at hw₁ hw₂
      dsimp only at hEq
      have h1 := snocWalk_initWalk w₁
      have h2 := snocWalk_initWalk w₂
      rw [hw₁.finish (G.closedBallGraph i L)] at h1
      rw [hw₂.finish (G.closedBallGraph i L)] at h2
      rw [← h1, ← h2, hEq]
  exact hinj.trans card_biUnion_le

private lemma treeAugWalk_step_partition_precise {L : ℕ} {i : V}
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (hT : (G.closedBallGraph i L).IsTree) (j : G.closedBallSet i L) :
    univ.filter
        (fun u : G.closedBallSet i L ↦ u = j ∨ (G.closedBallGraph i L).Adj u j) ⊆
      insert j {treeParent hT (G.closedBallRoot i L) j} ∪
        univ.filter (fun u : G.closedBallSet i L ↦
          (G.closedBallGraph i L).Adj j u ∧
            treeDistToRoot hT (G.closedBallRoot i L) u =
              treeDistToRoot hT (G.closedBallRoot i L) j + 1) := by
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu
  rw [mem_union, mem_insert, mem_singleton, mem_filter]
  rcases hu with rfl | hadj
  · exact Or.inl (Or.inl rfl)
  · rcases treeAdj_dichotomy hT (G.closedBallRoot i L) hadj with ⟨_, hparent⟩ | ⟨hdist, _⟩
    · exact Or.inl (Or.inr hparent)
    · exact Or.inr ⟨mem_univ u, hadj.symm, hdist⟩

private lemma sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℝ)
    (hf : 0 ≤ f a) :
    ∑ u ∈ insert a s, f u ≤ f a + ∑ u ∈ s, f u := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]
    linarith
  · rw [sum_insert ha]

private lemma card_treeAugWalkFinset_bound [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {d : ℕ}
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (htree : IsLocallyRootedTree G L i d) (hd : 1 ≤ d) :
    ∀ (m : ℕ) (j : G.closedBallSet i L),
      (m < treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j →
        (treeAugWalkFinset G L m i j).card = 0) ∧
      ((treeAugWalkFinset G L m i j).card : ℝ) ≤
        (3 : ℝ) ^ m *
          (Real.sqrt (d : ℝ)) ^
            (m - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j)
  | 0, j => by
    constructor
    · intro hlt
      have hj : j ≠ G.closedBallRoot i L := by
        intro hEq
        rw [(treeDistToRoot_eq_zero_iff htree.isTree_induce (G.closedBallRoot i L) j).mpr hEq]
          at hlt
        omega
      rw [card_treeAugWalkFinset_zero]
      exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim
    · rw [card_treeAugWalkFinset_zero]
      split_ifs with hj
      · simp
      · norm_num
  | m + 1, j => by
    have ih := card_treeAugWalkFinset_bound htree hd m
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have hstep := card_treeAugWalkFinset_succ_le L m i j
    have hsub := treeAugWalk_step_partition_precise htree.isTree_induce j
    let C := univ.filter (fun u : G.closedBallSet i L ↦
      (G.closedBallGraph i L).Adj j u ∧
        treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) u =
          treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1)
    have hC_card : C.card ≤ d := by
      refine (card_le_card (fun u hu ↦ ?_)).trans (card_treeChildren_le htree j)
      simp only [C, mem_filter, mem_univ, true_and] at hu ⊢
      exact hu.1
    obtain ⟨hp_le, hp_ge⟩ :=
      treeDistToRoot_treeParent_le_add_one htree.isTree_induce (G.closedBallRoot i L) j
    constructor
    · intro hlt
      rw [← Nat.le_zero]
      refine hstep.trans ?_
      rw [Nat.le_zero, sum_eq_zero_iff]
      intro u hu
      have hu_mem := hsub hu
      rw [mem_union, mem_insert, mem_singleton, mem_filter] at hu_mem
      rcases hu_mem with (rfl | rfl) | ⟨_, _, hdist⟩
      · exact (ih u).1 (by omega)
      · exact (ih (treeParent htree.isTree_induce (G.closedBallRoot i L) j)).1 (by omega)
      · exact (ih u).1 (by omega)
    · by_cases hlt : m + 1 < treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j
      · have h0 : (treeAugWalkFinset G L (m + 1) i j).card = 0 := by
          rw [← Nat.le_zero]
          refine hstep.trans ?_
          rw [Nat.le_zero, sum_eq_zero_iff]
          intro u hu
          have hu_mem := hsub hu
          rw [mem_union, mem_insert, mem_singleton, mem_filter] at hu_mem
          rcases hu_mem with (rfl | rfl) | ⟨_, _, hdist⟩
          · exact (ih u).1 (by omega)
          · exact (ih (treeParent htree.isTree_induce (G.closedBallRoot i L) j)).1 (by omega)
          · exact (ih u).1 (by omega)
        rw [h0, Nat.cast_zero]
        positivity
      · push Not at hlt
        set p := treeParent htree.isTree_induce (G.closedBallRoot i L) j
        have hcast :
            ((treeAugWalkFinset G L (m + 1) i j).card : ℝ) ≤
              ((treeAugWalkFinset G L m i j).card : ℝ) +
                ((treeAugWalkFinset G L m i p).card : ℝ) +
                ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) := by
          have h1 :
              ((treeAugWalkFinset G L (m + 1) i j).card : ℝ) ≤
                ∑ u ∈ univ.filter
                    (fun u : G.closedBallSet i L ↦
                      u = j ∨ (G.closedBallGraph i L).Adj u j),
                  ((treeAugWalkFinset G L m i u).card : ℝ) := by
            exact_mod_cast hstep
          have h2 :
              ∑ u ∈ univ.filter
                  (fun u : G.closedBallSet i L ↦
                    u = j ∨ (G.closedBallGraph i L).Adj u j),
                ((treeAugWalkFinset G L m i u).card : ℝ) ≤
                ∑ u ∈ insert j {p} ∪ C,
                  ((treeAugWalkFinset G L m i u).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
          have h3 :
              ∑ u ∈ insert j {p} ∪ C,
                ((treeAugWalkFinset G L m i u).card : ℝ) ≤
                ((treeAugWalkFinset G L m i j).card : ℝ) +
                  ((treeAugWalkFinset G L m i p).card : ℝ) +
                  ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) := by
            have hunion : insert j {p} ∪ C = insert j (insert p C) := by
              ext u
              simp
            rw [hunion]
            have h3a := sum_insert_le j (insert p C)
              (fun u ↦ ((treeAugWalkFinset G L m i u).card : ℝ)) (Nat.cast_nonneg _)
            have h3b := sum_insert_le p C
              (fun u ↦ ((treeAugWalkFinset G L m i u).card : ℝ)) (Nat.cast_nonneg _)
            exact (h3a.trans (add_le_add_right h3b _)).trans (le_of_eq (add_assoc _ _ _).symm)
          exact h1.trans (h2.trans h3)
        have hterm1 :
            ((treeAugWalkFinset G L m i j).card : ℝ) ≤
              (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
          refine ((ih j).2).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hsqrt_ge_one (by omega)) (by positivity)
        have hterm2 :
            ((treeAugWalkFinset G L m i p).card : ℝ) ≤
              (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
          refine ((ih p).2).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hsqrt_ge_one (by omega)) (by positivity)
        have hterm3 :
            ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) ≤
              (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
          by_cases hjm : treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1 ≤ m
          · calc
              ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) ≤
                  ∑ _u ∈ C,
                    (3 : ℝ) ^ m *
                      (Real.sqrt (d : ℝ)) ^
                        (m - (treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1)) :=
                by
                refine sum_le_sum fun u hu ↦ ?_
                have hdist :
                    treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) u =
                      treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1 :=
                  (mem_filter.mp hu).2.2
                have hiu := (ih u).2
                rwa [hdist] at hiu
              _ = (C.card : ℝ) *
                    ((3 : ℝ) ^ m *
                      (Real.sqrt (d : ℝ)) ^
                        (m - (treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1))) :=
                by rw [sum_const, nsmul_eq_mul]
              _ ≤ (d : ℝ) *
                    ((3 : ℝ) ^ m *
                      (Real.sqrt (d : ℝ)) ^
                        (m - (treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1))) :=
                by gcongr
              _ = (3 : ℝ) ^ m *
                    ((Real.sqrt (d : ℝ)) ^ 2 *
                      (Real.sqrt (d : ℝ)) ^
                        (m - (treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1))) :=
                by
                  rw [Real.sq_sqrt (Nat.cast_nonneg d)]
                  ring
              _ = (3 : ℝ) ^ m *
                    (Real.sqrt (d : ℝ)) ^
                      (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
                rw [← pow_add]
                congr 2
                omega
          · have hzero : ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) = 0 := by
              refine sum_eq_zero fun u hu ↦ ?_
              have hdist :
                  treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) u =
                    treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j + 1 :=
                (mem_filter.mp hu).2.2
              rw [(ih u).1 (by omega), Nat.cast_zero]
            rw [hzero]
            positivity
        calc
          ((treeAugWalkFinset G L (m + 1) i j).card : ℝ) ≤
              ((treeAugWalkFinset G L m i j).card : ℝ) +
                ((treeAugWalkFinset G L m i p).card : ℝ) +
                ∑ u ∈ C, ((treeAugWalkFinset G L m i u).card : ℝ) := hcast
          _ ≤ (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) +
              (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) +
              (3 : ℝ) ^ m *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = (3 : ℝ) ^ (m + 1) *
                (Real.sqrt (d : ℝ)) ^
                  (m + 1 - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
            rw [pow_succ]
            ring

private lemma treeAugWalkFinset_card_sq_le [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {d : ℕ}
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (htree : IsLocallyRootedTree G L i d) (hd : 1 ≤ d) (j : G.closedBallSet i L) :
    ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
      (3 : ℝ) ^ (2 * L) *
        (d : ℝ) ^ (L - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j) := by
  have hb := (card_treeAugWalkFinset_bound htree hd L j).2
  have hsq :
      ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
        ((3 : ℝ) ^ L *
          (Real.sqrt (d : ℝ)) ^
            (L - treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  refine hsq.trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, mul_comm L 2]
  congr 1
  rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma sum_treeAugWalkFinset_card_sq_le [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} {i : V} {d : ℕ}
    [Fintype (G.closedBallSet i L)] [DecidableEq (G.closedBallSet i L)]
    [DecidableRel (G.closedBallGraph i L).Adj]
    (htree : IsLocallyRootedTree G L i d) (hd : 1 ≤ d) :
    ∑ j : G.closedBallSet i L, ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
      ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L := by
  have hpart :
      ∑ j : G.closedBallSet i L, ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 =
        ∑ r ∈ range (L + 1),
          ∑ j ∈ univ.filter
            (fun j : G.closedBallSet i L ↦
              treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r),
            ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 := by
    rw [← sum_biUnion]
    · symm
      refine sum_subset (subset_univ _) fun j _ hjnot ↦ ?_
      have hgt : L < treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j := by
        by_contra hle
        push Not at hle
        apply hjnot
        rw [mem_biUnion]
        exact ⟨treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j,
          mem_range.mpr (Nat.lt_succ_of_le hle), by simp⟩
      have h0 := (card_treeAugWalkFinset_bound htree hd L j).1 hgt
      simp [h0]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [mem_filter, mem_univ, true_and] at hj₁ hj₂
      exact hne (hj₁.symm.trans hj₂)
  rw [hpart]
  have hlayer : ∀ r ∈ range (L + 1),
      ∑ j ∈ univ.filter
          (fun j : G.closedBallSet i L ↦
            treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r),
          ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
        (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L := by
    intro r hr
    have hr_le : r ≤ L := Nat.le_of_lt_succ (mem_range.mp hr)
    calc
      ∑ j ∈ univ.filter
          (fun j : G.closedBallSet i L ↦
            treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r),
          ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
          ∑ _j ∈ univ.filter
              (fun j : G.closedBallSet i L ↦
                treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r),
            (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ (L - r) := by
        refine sum_le_sum fun j hj ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hj
        rw [← hj]
        exact treeAugWalkFinset_card_sq_le htree hd j
      _ = ((univ.filter (fun j : G.closedBallSet i L ↦
              treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r)).card : ℝ) *
            ((3 : ℝ) ^ (2 * L) * (d : ℝ) ^ (L - r)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ((d ^ r : ℕ) : ℝ) * ((3 : ℝ) ^ (2 * L) * (d : ℝ) ^ (L - r)) := by
        gcongr
        exact_mod_cast card_treeDistToRoot_eq_le htree r
      _ = (3 : ℝ) ^ (2 * L) * ((d : ℝ) ^ r * (d : ℝ) ^ (L - r)) := by
        push_cast
        ring
      _ = (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hr_le]
  calc
    ∑ r ∈ range (L + 1),
        ∑ j ∈ univ.filter
          (fun j : G.closedBallSet i L ↦
            treeDistToRoot htree.isTree_induce (G.closedBallRoot i L) j = r),
          ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 ≤
        ∑ _r ∈ range (L + 1), (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L :=
      sum_le_sum hlayer
    _ = ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

/-- Locally rooted tree variance upper bound for GraphSAGE ($S^L$, Proposition 1): if
`G.closedBallGraph i L` is a tree and all vertices in `G.closedBallFinset i L` have edge degree
$d$ in $G$, then
$\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \le 4 (d + 1)^{-L} (L + 1) 3^{2L}$
(`camera-ready.tex:256-260`, `529-571`). -/
theorem prop_tree_structure [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} {i : V} {d : ℕ}
    (htree : IsLocallyRootedTree G L i d) :
    ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ ≤
      4 * ((d : ℝ) + 1) ^ (-(L : ℤ)) * ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
  have hsum_restrict :
      ∑ j : V, ((graphSageOp G ^ L) i j) ^ 2 =
        ∑ j ∈ G.closedBallFinset i L, ((graphSageOp G ^ L) i j) ^ 2 := by
    symm
    refine sum_subset (subset_univ _) fun j _ hjnot ↦ ?_
    rw [graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset G hjnot, sq, mul_zero]
  rw [hsum_restrict]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hrow : ∑ j ∈ G.closedBallFinset i L, (graphSageOp G ^ L) i j = 1 :=
      sum_graphSageOp_pow_closedBallFinset G L i
    have hle_one : ∑ j ∈ G.closedBallFinset i L, ((graphSageOp G ^ L) i j) ^ 2 ≤ 1 := by
      calc
        ∑ j ∈ G.closedBallFinset i L, ((graphSageOp G ^ L) i j) ^ 2 ≤
            ∑ j ∈ G.closedBallFinset i L, (graphSageOp G ^ L) i j := by
          refine sum_le_sum fun j hj ↦ ?_
          have h0 : 0 ≤ (graphSageOp G ^ L) i j := graphSageOp_pow_nonneg G L i j
          have h1 : (graphSageOp G ^ L) i j ≤ 1 := by
            rw [← hrow]
            exact single_le_sum (fun j' _ ↦ graphSageOp_pow_nonneg G L i j') hj
          nlinarith
        _ = 1 := hrow
    refine hle_one.trans ?_
    simp only [Nat.cast_zero, zero_add, _root_.one_zpow]
    have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * L) := one_le_pow₀ (by norm_num)
    nlinarith
  · classical
    have : Fintype (G.closedBallSet i L) := Fintype.ofFinite _
    let e : ↥(G.closedBallFinset i L) ≃ G.closedBallSet i L :=
      Equiv.subtypeEquivRight fun _ ↦ mem_closedBallFinset_iff_mem_closedBallSet G
    have hwalk_sum :
        ∑ j ∈ G.closedBallFinset i L, ((graphSageOp G ^ L) i j) ^ 2 ≤
          (((d : ℝ) + 1)⁻¹) ^ (2 * L) *
            ∑ j : G.closedBallSet i L, ((treeAugWalkFinset G L L i j).card : ℝ) ^ 2 := by
      rw [← sum_attach (G.closedBallFinset i L) (fun j ↦ ((graphSageOp G ^ L) i j) ^ 2)]
      change ∑ j : ↥(G.closedBallFinset i L), ((graphSageOp G ^ L) i j.1) ^ 2 ≤ _
      rw [Fintype.sum_equiv e (fun j ↦ ((graphSageOp G ^ L) i j.1) ^ 2)
        (fun j ↦ ((graphSageOp G ^ L) i j.1) ^ 2) (fun _ ↦ rfl)]
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [graphSageOp_pow_apply_of_isLocallyRootedTree htree j.1, mul_pow, ← pow_mul,
        mul_comm L 2, mul_comm (((d : ℝ) + 1)⁻¹ ^ (2 * L))]
      gcongr
      exact_mod_cast card_augWalkFinset_le_treeAugWalkFinset L i j
    have htree_sum := sum_treeAugWalkFinset_card_sq_le htree hd
    have hcomb := hwalk_sum.trans
      (mul_le_mul_of_nonneg_left htree_sum (by positivity))
    refine hcomb.trans ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd_le : (d : ℝ) ^ L ≤ ((d : ℝ) + 1) ^ L :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) L
    have hpow_cancel :
        (((d : ℝ) + 1)⁻¹) ^ (2 * L) * ((d : ℝ) + 1) ^ L =
          ((d : ℝ) + 1) ^ (-(L : ℤ)) := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hd_pos),
        one_pow, mul_one, _root_.zpow_neg, zpow_natCast, inv_pow]
    calc
      (((d : ℝ) + 1)⁻¹) ^ (2 * L) * (((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) * (d : ℝ) ^ L) ≤
          (((d : ℝ) + 1)⁻¹) ^ (2 * L) *
            (((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) * ((d : ℝ) + 1) ^ L) := by
        gcongr
      _ = (((d : ℝ) + 1)⁻¹ ^ (2 * L) * ((d : ℝ) + 1) ^ L) *
            ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) := by
        ring
      _ = 1 * ((d : ℝ) + 1) ^ (-(L : ℤ)) * ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) := by
        rw [hpow_cancel, one_mul]
      _ ≤ 4 * ((d : ℝ) + 1) ^ (-(L : ℤ)) * ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) := by
        gcongr
        norm_num

/-- Locally rooted tree variance upper bound for GCN ($T^L$, Proposition 1'): if
`G.closedBallGraph i L` is a tree and all vertices in `G.closedBallFinset i L` have edge degree
$d$ in $G$, then
$\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \le 4 (d + 1)^{-L} (L + 1) 3^{2L}$
(`customthm{1'}`, `camera-ready.tex:601-618`). -/
theorem prop_tree_structure_gcn [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} {i : V} {d : ℕ}
    (htree : IsLocallyRootedTree G L i d) :
    ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ ≤
      4 * ((d : ℝ) + 1) ^ (-(L : ℤ)) * ((L : ℝ) + 1) * (3 : ℝ) ^ (2 * L) := by
  have hEq :
      ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ =
        ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
    rw [expected_matrix_mul_noise_coord_sq hε (gcnOp G ^ L) i,
      expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [gcnOp_pow_apply_eq_graphSageOp_pow_apply_of_isLocallyRootedTree htree j]
  rw [hEq]
  exact prop_tree_structure hε htree

end LocallyRootedTree

end Papers.arxiv_2410_20068
