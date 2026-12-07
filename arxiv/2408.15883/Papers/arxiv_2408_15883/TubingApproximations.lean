module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChordDiagram.Basic
public import PaperLib.Combinatorics.RecursiveTree.LeafTubing
public import PaperLib.Combinatorics.RecursiveTree.PlaneBinaryTubing
public import Papers.arxiv_2408_15883.IntermediateODEs
public import Papers.arxiv_2408_15883.LadderChainTubings

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Tubing Specializations: Odd-Insertion and Chord / Leaf-Tubing Approximations

Formalizes the combinatorial tree-tubing interpretations of the two intermediate approximations in
Section 3.1.3 of `arXiv:2408.15883v3` (`resurgent_tubings.tex`, lines 616–656) under standard Lean
axioms:

1. **Odd-insertion / even-level combinatorics (lines 620–625)**:
   `slotParentDepth`, `vertexDepth`, `odd_iff_even_slotParentDepth`, `vertexDepth_parentAtSlot`,
   `IsOddInsertionTubing`, `isOddInsertionTubing_graftEquiv_iff`, `oddTubingGamma`,
   `oddTubingOuter`, `isOddSolution_oddTubing`, `oddTubingGamma_eq_oddAnomalousDim`,
   `oddTubingOuter_eq_oddOuterSeries`, and
   `card_planeBinaryTubing_isOddInsertion_eq_coeff_oddAnomalousDim_one`.
2. **Chord / leaf-tubing combinatorics and factorization (lines 641–655)**:
   `isLeafTubing_graftEquiv_iff`, `chordTubingGamma`, `chordTubingOuter`,
   `isChordSolution_chordTubing`, `chordTubingGamma_eq_chordAnomalousDim`,
   `chordTubingOuter_eq_chordOuterSeries`, `compatibleLabelingCount_of_isLeafTubing`,
   `coeff_succ_chordTubingGamma_eq_mul_doubleFactorial`,
   `coeff_succ_chordTubingGamma_eq_mul_card_perfectMatching`,
   `coeff_succ_chordTubingGamma_eq_mul_card_orientable_signedChordDiagram`, their counterparts for
   `chordAnomalousDim`, and explicit witnesses separating odd-insertion tubings from leaf tubings.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`, Section 3.1.3):
  - Lines 620–625: `slotParentDepth`, `vertexDepth`, `odd_iff_even_slotParentDepth`,
    `vertexDepth_parentAtSlot`, `IsOddInsertionTubing`, `isOddInsertionTubing_graftEquiv_iff`,
    `oddTubingGamma`, `oddTubingOuter`, `isOddSolution_oddTubing`,
    `oddTubingGamma_eq_oddAnomalousDim`, `oddTubingOuter_eq_oddOuterSeries`,
    `card_planeBinaryTubing_isOddInsertion_eq_coeff_oddAnomalousDim_one`.
  - Lines 641–655: `isLeafTubing_graftEquiv_iff`, `chordTubingGamma`, `chordTubingOuter`,
    `isChordSolution_chordTubing`, `chordTubingGamma_eq_chordAnomalousDim`,
    `chordTubingOuter_eq_chordOuterSeries`, `compatibleLabelingCount_of_isLeafTubing`,
    `coeff_succ_chordTubingGamma_eq_mul_doubleFactorial`,
    `coeff_succ_chordAnomalousDim_eq_mul_doubleFactorial`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators Nat

/-! ### Shared Grafting Bridge -/

private theorem graftEquiv_mapped_subtrees {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
    let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
    let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
    let s₁ := p.2.1.tree.indexPreOrder.map ι₁
    let s₂ := p.2.2.1.tree.indexPreOrder.map ι₂
    let στ₁ := OrderedTree.mapTubing ι₁ p.2.1.tubing.tubes
    let στ₂ := OrderedTree.mapTubing ι₂ p.2.2.1.tubing.tubes
    s₁.IsDistinctLabels ∧ s₂.IsDistinctLabels ∧ Disjoint s₁.vertexFinset s₂.vertexFinset ∧
      s₁.IsBinaryTubing στ₁ ∧ s₂.IsBinaryTubing στ₂ ∧
      s₂.graftAtSlot p.2.2.2.1 s₁ = x.tree.indexPreOrder ∧
      OrderedTree.graftTubing s₂ s₁ στ₂ στ₁ = x.tubing.tubes := by
  intro x ι₁ ι₂ s₁ s₂ στ₁ στ₂
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have hpart := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have hdisj_idx : Disjoint (p.2.1.tree.indexFrom p.1.1).vertexFinset
      p.2.2.1.tree.indexPreOrder.vertexFinset := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    have h1 : v ∈ Finset.Ico p.1.1 (p.1.1 + p.2.1.tree.nodeCount) := by
      simpa [OrderedTree.vertexFinset_indexFrom] using hv₁
    have h2 : v ∈ Finset.Ico 0 p.2.2.1.tree.nodeCount := by
      simpa [OrderedTree.indexPreOrder_def, OrderedTree.vertexFinset_indexFrom] using hv₂
    rw [Finset.mem_Ico] at h1 h2; have := p.2.2.1.nodeCount_tree; omega
  set ttilde := p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.1 (p.2.1.tree.indexFrom p.1.1)
  have hrel_map : ttilde.map (OrderedTree.planeBinaryTubingGraftRelabel p) =
      x.tree.indexPreOrder := by
    have htree : x.tree = p.2.2.1.tree.graftAtSlot p.2.2.2.1 p.2.1.tree :=
      OrderedTree.planeBinaryTubingGraftEquiv_tree n hn p
    rw [OrderedTree.planeBinaryTubingGraftRelabel_def, ← htree]
    refine OrderedTree.map_preOrderRelabel
      (OrderedTree.isDistinctLabels_graftAtSlot_of_disjoint
        (p.2.1.tree.isDistinctLabels_indexFrom p.1.1) p.2.2.1.tree.isDistinctLabels_indexPreOrder
        hdisj_idx p.2.2.2.1) ?_
    dsimp only [ttilde, x]
    rw [OrderedTree.map_graftAtSlot, OrderedTree.map_unit_indexFrom,
      OrderedTree.map_unit_indexPreOrder, OrderedTree.map_unit_indexPreOrder, htree]
  have hs₁_eq :
      s₁ = (p.2.1.tree.indexFrom p.1.1).map (OrderedTree.planeBinaryTubingGraftRelabel p) := by
    dsimp only [s₁, ι₁]
    rw [OrderedTree.planeBinaryTubingGraftLeftMap_def, ← OrderedTree.indexPreOrder_map_add,
      OrderedTree.map_comp]; rfl
  refine ⟨OrderedTree.isDistinctLabels_map_of_injOn p.2.1.tree.isDistinctLabels_indexPreOrder hinj₁,
    OrderedTree.isDistinctLabels_map_of_injOn p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂,
    by simpa only [s₁, s₂, OrderedTree.vertexFinset_map] using hpart.1,
    OrderedTree.isBinaryTubing_mapTubing hinj₁ p.2.1.tubing.isBinaryTubing,
    OrderedTree.isBinaryTubing_mapTubing hinj₂ p.2.2.1.tubing.isBinaryTubing, ?_,
    (OrderedTree.planeBinaryTubingGraftEquiv_tubing_tubes n hn p).symm⟩
  rw [hs₁_eq]; dsimp only [s₂, ι₂]
  rw [OrderedTree.planeBinaryTubingGraftRightMap_def, ← OrderedTree.map_graftAtSlot]
  exact hrel_map

/-! ### 1. Odd-Insertion / Even-Level Combinatorics (Section 3.1.3) -/

section OddInsertionTubings

mutual
  /-- Depth of `t.parentAtSlot pos` inside `t` (`0` at the root, `d + 1` inside a child subtree). -/
  def slotParentDepth {α : Type*} : OrderedTree α → ℕ → ℕ
    | .node _ cs, pos => slotParentDepthInChildren cs pos
  /-- Auxiliary slot-parent depth across a list of sibling subtrees. -/
  def slotParentDepthInChildren {α : Type*} : List (OrderedTree α) → ℕ → ℕ
    | [], _ => 0
    | c :: cs, pos =>
      if pos ≤ 1 then 0
      else if pos ≤ c.slotCount + 1 then slotParentDepth c (pos - 1) + 1
      else slotParentDepthInChildren cs (pos - (c.slotCount + 1))
end

theorem slotParentDepth_def {α : Type*} (t : OrderedTree α) (pos : ℕ) :
    slotParentDepth t pos = slotParentDepthInChildren t.children pos := by cases t; rfl

@[simp]
theorem slotParentDepth_leaf {α : Type*} (r : α) (pos : ℕ) :
    slotParentDepth (OrderedTree.node r []) pos = 0 := by rfl

@[simp]
theorem slotParentDepth_cons {α : Type*} (r : α) (c : OrderedTree α) (cs : List (OrderedTree α))
    (pos : ℕ) :
    slotParentDepth (OrderedTree.node r (c :: cs)) pos =
      if pos ≤ 1 then 0
      else if pos ≤ c.slotCount + 1 then slotParentDepth c (pos - 1) + 1
      else slotParentDepth (OrderedTree.node r cs) (pos - (c.slotCount + 1)) := by rfl

/-- Section 3.1.3 parity correspondence: for every contour slot `1 ≤ pos ≤ t.slotCount`, `pos` is
odd iff the parent vertex under which `pos` attaches lies at even depth in `t` (root at depth `0`).
-/
theorem odd_iff_even_slotParentDepth {α : Type*} (t : OrderedTree α) {pos : ℕ}
    (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t.slotCount) :
    Odd pos ↔ Even (slotParentDepth t pos) := by
  induction t generalizing pos with
  | node r cs ih =>
    induction cs generalizing pos with
    | nil =>
      have hsc : (OrderedTree.node r []).slotCount = 1 := by
        rw [OrderedTree.slotCount_def, OrderedTree.nodeCount_leaf]
      obtain rfl : pos = 1 := by omega
      simp
    | cons c cs ihcs =>
      have hsc_c : c.slotCount = 2 * c.nodeCount - 1 := OrderedTree.slotCount_def c
      have hnc_c : 1 ≤ c.nodeCount := c.nodeCount_pos
      have hslot_step : (OrderedTree.node r (c :: cs)).slotCount =
          c.slotCount + 1 + (OrderedTree.node r cs).slotCount := by
        rw [OrderedTree.slotCount_def, OrderedTree.slotCount_def, OrderedTree.slotCount_def,
          OrderedTree.nodeCount_node, OrderedTree.nodeCount_node]
        simp only [List.map_cons, List.sum_cons]
        have : 1 ≤ 1 + (cs.map OrderedTree.nodeCount).sum := by omega
        omega
      rw [slotParentDepth_cons]; split_ifs with h1 h2
      · obtain rfl : pos = 1 := by omega
        simp
      · have hih := ih c List.mem_cons_self (pos := pos - 1) (by omega) (by omega)
        rw [Nat.even_add_one, ← hih]
        conv_lhs => rw [show pos = (pos - 1) + 1 by omega]
        rw [Nat.odd_add_one, Nat.not_odd_iff_even]
      · have hih := ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (pos := pos - (c.slotCount + 1)) (by omega) (by omega)
        rw [← hih]; conv_lhs => rw [show pos = pos - (c.slotCount + 1) + 2 * c.nodeCount by omega]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - c.nodeCount, by omega⟩,
          fun ⟨k, hk⟩ ↦ ⟨k + c.nodeCount, by omega⟩⟩

mutual
  /-- Depth of vertex `v` in `t` (`0` at the root `t.label`, `d + 1` inside a child subtree, and `0`
  if `v ∉ t.vertexFinset`). -/
  def vertexDepth {α : Type*} [DecidableEq α] : OrderedTree α → α → ℕ
    | .node r cs, v => if v = r then 0 else vertexDepthInChildren cs v
  /-- Auxiliary vertex-depth lookup across a list of sibling subtrees. -/
  def vertexDepthInChildren {α : Type*} [DecidableEq α] : List (OrderedTree α) → α → ℕ
    | [], _ => 0
    | c :: cs, v => if v ∈ c.vertexFinset then vertexDepth c v + 1 else vertexDepthInChildren cs v
end

theorem vertexDepth_def {α : Type*} [DecidableEq α] (t : OrderedTree α) (v : α) :
    vertexDepth t v = if v = t.label then 0 else vertexDepthInChildren t.children v := by
  cases t; rfl

@[simp]
theorem vertexDepth_label {α : Type*} [DecidableEq α] (t : OrderedTree α) :
    vertexDepth t t.label = 0 := by cases t; simp [vertexDepth]

@[simp]
theorem vertexDepth_node {α : Type*} [DecidableEq α] (r : α) (cs : List (OrderedTree α)) (v : α) :
    vertexDepth (OrderedTree.node r cs) v =
      if v = r then 0 else vertexDepthInChildren cs v := by rfl

private theorem vertexDepthInChildren_eq_of_mem {α : Type*} [DecidableEq α]
    {cs : List (OrderedTree α)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    {c : OrderedTree α} (hc : c ∈ cs) {v : α} (hv : v ∈ c.vertexFinset) :
    vertexDepthInChildren cs v = vertexDepth c v + 1 := by
  induction cs with
  | nil => exact nomatch hc
  | cons c' cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hc with rfl | hcs
    · simp [vertexDepthInChildren, hv]
    · have hnot : v ∉ c'.vertexFinset := fun hv' ↦
        hhead c hcs (OrderedTree.mem_vertexFinset_iff.mp hv')
          (OrderedTree.mem_vertexFinset_iff.mp hv)
      simp only [vertexDepthInChildren, hnot, ↓reduceIte]
      exact ih htail hcs

/-- Along every directed child-to-parent edge `(u, v) ∈ t.edgeFinset` of a distinct-label tree `t`,
`vertexDepth t u = vertexDepth t v + 1`. -/
theorem vertexDepth_eq_succ_of_mem_edgeFinset {α : Type*} [DecidableEq α] {t : OrderedTree α}
    (ht : t.IsDistinctLabels) {u v : α} (he : (u, v) ∈ t.edgeFinset) :
    vertexDepth t u = vertexDepth t v + 1 := by
  induction t generalizing u v with
  | node r cs ih =>
    have hnd := OrderedTree.isDistinctLabels_node_iff.mp ht
    rw [OrderedTree.edgeFinset_node, Finset.mem_biUnion] at he
    rcases he with ⟨c, hc, hce⟩
    have hcm := List.mem_toFinset.mp hc
    rcases Finset.mem_insert.mp hce with hEq | hec
    · obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEq
      have hne : c.label ≠ r := fun h ↦ hnd.1 c hcm (h ▸ c.label_mem_preOrderLabels)
      rw [hu_eq, hv_eq, vertexDepth_node, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        vertexDepthInChildren_eq_of_mem hnd.2.2 hcm c.label_mem_vertexFinset,
        vertexDepth_label, vertexDepth_node, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hu_c := OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset hec
      have hv_c := OrderedTree.snd_mem_vertexFinset_of_mem_edgeFinset hec
      have hu_ne : u ≠ r := fun h ↦ hnd.1 c hcm (h ▸ OrderedTree.mem_vertexFinset_iff.mp hu_c)
      have hv_ne : v ≠ r := fun h ↦ hnd.1 c hcm (h ▸ OrderedTree.mem_vertexFinset_iff.mp hv_c)
      rw [vertexDepth_node, ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne,
        vertexDepth_node, ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne,
        vertexDepthInChildren_eq_of_mem hnd.2.2 hcm hu_c,
        vertexDepthInChildren_eq_of_mem hnd.2.2 hcm hv_c,
        ih c hcm (hnd.2.1 c hcm) hec]

private theorem vertexDepth_eq_of_edgeFinset {α : Type*} [DecidableEq α] {t : OrderedTree α}
    (ht : t.IsDistinctLabels) {d : α → ℕ} (h0 : d t.label = 0)
    (hstep : ∀ u v, (u, v) ∈ t.edgeFinset → d u = d v + 1)
    {v : α} (hv : v ∈ t.vertexFinset) : d v = vertexDepth t v := by
  have hreach := OrderedTree.reflTransGen_tubeRoot ht (OrderedTree.isTube_vertexFinset ht) hv
  rw [OrderedTree.tubeRoot_vertexFinset ht] at hreach
  clear hv
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rw [h0, vertexDepth_label]
  | head hab _ ih =>
    have he := (OrderedTree.mem_inducedEdgeFinset_iff.mp hab).1
    rw [hstep _ _ he, vertexDepth_eq_succ_of_mem_edgeFinset ht he, ih]

/-- On any distinct-label tree `t`, `vertexDepth t (t.parentAtSlot pos)` equals
`slotParentDepth t pos`. -/
theorem vertexDepth_parentAtSlot {α : Type*} [DecidableEq α] {t : OrderedTree α}
    (ht : t.IsDistinctLabels) (pos : ℕ) :
    vertexDepth t (t.parentAtSlot pos) = slotParentDepth t pos := by
  induction t generalizing pos with
  | node r cs ih =>
    induction cs generalizing pos with
    | nil => simp [OrderedTree.parentAtSlot_leaf, slotParentDepth_leaf]
    | cons c cs ihcs =>
      have hnd := OrderedTree.isDistinctLabels_node_iff.mp ht
      have hcs_dist : (OrderedTree.node r cs).IsDistinctLabels :=
        OrderedTree.isDistinctLabels_node_iff.mpr
          ⟨fun d hd ↦ hnd.1 d (List.mem_cons_of_mem c hd),
            fun d hd ↦ hnd.2.1 d (List.mem_cons_of_mem c hd),
            (List.pairwise_cons.mp hnd.2.2).2⟩
      rw [OrderedTree.parentAtSlot_cons, slotParentDepth_cons]
      split_ifs with h1 h2
      · simp
      · have hmem := c.parentAtSlot_mem_preOrderLabels (pos - 1)
        have hne : c.parentAtSlot (pos - 1) ≠ r := fun h ↦ hnd.1 c List.mem_cons_self (h ▸ hmem)
        rw [vertexDepth_node, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          vertexDepthInChildren_eq_of_mem hnd.2.2 List.mem_cons_self
            (OrderedTree.mem_vertexFinset_iff.mpr hmem),
          ih c List.mem_cons_self (hnd.2.1 c List.mem_cons_self) (pos - 1)]
      · let v := (OrderedTree.node r cs).parentAtSlot (pos - (c.slotCount + 1))
        have hv_mem : v ∈ (OrderedTree.node r cs).preOrderLabels :=
          (OrderedTree.node r cs).parentAtSlot_mem_preOrderLabels _
        have hv_not_c : v ∉ c.vertexFinset := fun hvc ↦ by
          rcases OrderedTree.mem_preOrderLabels_node_iff.mp hv_mem with hvr | ⟨d, hd, hvd⟩
          · exact hnd.1 c List.mem_cons_self (hvr ▸ OrderedTree.mem_vertexFinset_iff.mp hvc)
          · exact (List.pairwise_cons.mp hnd.2.2).1 d hd
              (OrderedTree.mem_vertexFinset_iff.mp hvc) hvd
        have hstep : vertexDepth (OrderedTree.node r (c :: cs)) v =
            vertexDepth (OrderedTree.node r cs) v := by
          rw [vertexDepth_node, vertexDepth_node]
          by_cases hvr : v = r
          · simp [hvr]
          · simp [hvr, vertexDepthInChildren, hv_not_c]
        exact hstep.trans
          (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) hcs_dist (pos - (c.slotCount + 1)))

private theorem vertexDepth_inducedSubtree_eq_of_inducedEdgeFinset_eq {α : Type*} [DecidableEq α]
    {t₁ t₂ : OrderedTree α} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    {U : Finset α} (hU₁ : t₁.IsTube U) (hU₂ : t₂.IsTube U)
    (he : t₁.inducedEdgeFinset U = t₂.inducedEdgeFinset U) {v : α} (hv : v ∈ U) :
    vertexDepth (t₁.inducedSubtree U) v = vertexDepth (t₂.inducedSubtree U) v := by
  have hrt : t₁.tubeRoot U = t₂.tubeRoot U := by
    refine OrderedTree.eq_tubeRoot_of_notMem_parent ht₂ hU₂ (OrderedTree.tubeRoot_mem ht₁ hU₁)
      fun p hp hpe ↦ ?_
    have hmem : (t₁.tubeRoot U, p) ∈ t₂.inducedEdgeFinset U :=
      OrderedTree.mem_inducedEdgeFinset_iff.mpr ⟨hpe, OrderedTree.tubeRoot_mem ht₁ hU₁, hp⟩
    rw [← he, OrderedTree.mem_inducedEdgeFinset_iff] at hmem
    exact OrderedTree.tubeRoot_notMem_parent ht₁ hU₁ p hp hmem.1
  symm
  refine vertexDepth_eq_of_edgeFinset (OrderedTree.isDistinctLabels_inducedSubtree ht₁ hU₁)
    (d := vertexDepth (t₂.inducedSubtree U)) ?_ ?_
    (by rwa [OrderedTree.vertexFinset_inducedSubtree ht₁ hU₁])
  · rw [OrderedTree.label_inducedSubtree ht₁ hU₁, hrt, ← OrderedTree.label_inducedSubtree ht₂ hU₂,
      vertexDepth_label]
  · intro a b hab
    rw [OrderedTree.edgeFinset_inducedSubtree ht₁ hU₁, he,
      ← OrderedTree.edgeFinset_inducedSubtree ht₂ hU₂] at hab
    exact vertexDepth_eq_succ_of_mem_edgeFinset
      (OrderedTree.isDistinctLabels_inducedSubtree ht₂ hU₂) hab

private theorem vertexDepth_inducedSubtree_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {U : Finset α} (hU : t.IsTube U)
    {v : α} (hv : v ∈ U) :
    vertexDepth ((t.map f).inducedSubtree (U.image f)) (f v) =
      vertexDepth (t.inducedSubtree U) v := by
  have htf := OrderedTree.isDistinctLabels_map_of_injOn ht hf
  have hUf := (OrderedTree.isTube_map_image_iff hf hU.subset_vertexFinset).mpr hU
  refine vertexDepth_eq_of_edgeFinset (OrderedTree.isDistinctLabels_inducedSubtree ht hU)
    (d := fun x ↦ vertexDepth ((t.map f).inducedSubtree (U.image f)) (f x)) ?_ ?_
    (by rwa [OrderedTree.vertexFinset_inducedSubtree ht hU])
  · rw [OrderedTree.label_inducedSubtree ht hU, ← OrderedTree.tubeRoot_map_image ht hf hU,
      ← OrderedTree.label_inducedSubtree htf hUf, vertexDepth_label]
  · intro a b hab
    rw [OrderedTree.edgeFinset_inducedSubtree ht hU] at hab
    refine vertexDepth_eq_succ_of_mem_edgeFinset
      (OrderedTree.isDistinctLabels_inducedSubtree htf hUf) ?_
    rw [OrderedTree.edgeFinset_inducedSubtree htf hUf,
      OrderedTree.inducedEdgeFinset_map_image hf hU.subset_vertexFinset]
    exact mem_image_of_mem (Prod.map f f) hab

private theorem vertexDepth_inducedSubtree_vertexFinset {α : Type*} [DecidableEq α]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {v : α} (hv : v ∈ t.vertexFinset) :
    vertexDepth (t.inducedSubtree t.vertexFinset) v = vertexDepth t v := by
  have hVt := OrderedTree.isTube_vertexFinset ht
  refine vertexDepth_eq_of_edgeFinset ht (d := vertexDepth (t.inducedSubtree t.vertexFinset))
    ?_ ?_ hv
  · rw [← OrderedTree.tubeRoot_vertexFinset ht, ← OrderedTree.label_inducedSubtree ht hVt,
      vertexDepth_label]
  · intro a b hab
    refine vertexDepth_eq_succ_of_mem_edgeFinset
      (OrderedTree.isDistinctLabels_inducedSubtree ht hVt) ?_
    rw [OrderedTree.edgeFinset_inducedSubtree ht hVt, OrderedTree.mem_inducedEdgeFinset_iff]
    exact ⟨hab, OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset hab,
      OrderedTree.snd_mem_vertexFinset_of_mem_edgeFinset hab⟩

private theorem vertexDepth_graftAtSlot_right {α : Type*} [DecidableEq α]
    {t₁ t₂ : OrderedTree α} (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ)
    {v : α} (hv : v ∈ t₂.vertexFinset) :
    vertexDepth (t₂.graftAtSlot pos t₁) v = vertexDepth t₂ v := by
  refine vertexDepth_eq_of_edgeFinset ht₂ (d := vertexDepth (t₂.graftAtSlot pos t₁)) ?_ ?_ hv
  · rw [← OrderedTree.label_graftAtSlot t₂ pos t₁, vertexDepth_label]
  · intro a b hab
    exact vertexDepth_eq_succ_of_mem_edgeFinset
      (OrderedTree.isDistinctLabels_graftAtSlot_of_disjoint ht₁ ht₂ hdisj pos)
      (by rw [OrderedTree.edgeFinset_graftAtSlot]; exact mem_insert_of_mem (mem_union_right _ hab))

/-- Section 3.1.3 odd-insertion / even-level binary tubing predicate: `τ` is a binary tubing of `t`
such that for every non-singleton tube `A ∈ nonSingletonTubes τ`, the parent endpoint
`(t.bipartitionEdge τ A).2` of the cut edge lies at even depth inside the induced subtree
`t.inducedSubtree A`. -/
def IsOddInsertionTubing {α : Type*} [DecidableEq α] (t : OrderedTree α)
    (τ : Finset (Finset α)) : Prop :=
  t.IsBinaryTubing τ ∧
    ∀ A ∈ OrderedTree.nonSingletonTubes τ,
      Even (vertexDepth (t.inducedSubtree A) (t.bipartitionEdge τ A).2)

theorem isOddInsertionTubing_def {α : Type*} [DecidableEq α] (t : OrderedTree α)
    (τ : Finset (Finset α)) :
    IsOddInsertionTubing t τ ↔
      t.IsBinaryTubing τ ∧
      ∀ A ∈ OrderedTree.nonSingletonTubes τ,
        Even (vertexDepth (t.inducedSubtree A) (t.bipartitionEdge τ A).2) := Iff.rfl

theorem IsOddInsertionTubing.isBinaryTubing {α : Type*} [DecidableEq α] {t : OrderedTree α}
    {τ : Finset (Finset α)} (h : IsOddInsertionTubing t τ) : t.IsBinaryTubing τ := h.1

/-- Classical decidability instance for `IsOddInsertionTubing`. -/
noncomputable scoped instance instDecidableIsOddInsertionTubing {α : Type*} [DecidableEq α]
    (t : OrderedTree α) (τ : Finset (Finset α)) : Decidable (IsOddInsertionTubing t τ) :=
  Classical.propDecidable _

private theorem eq_bipartitionEdge_of_cross {α : Type*} [DecidableEq α]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ OrderedTree.nonSingletonTubes τ)
    {e : α × α} (heA : e ∈ t.inducedEdgeFinset A)
    (he1 : e.1 ∈ t.lowerPart τ A) (he2 : e.2 ∈ t.upperPart τ A) :
    e = t.bipartitionEdge τ A := by
  have hspec := OrderedTree.bipartitionEdge_spec ht hτ hA
  have hdisj := t.disjoint_upperPart_lowerPart τ A
  rw [hspec.2.2.2.2, mem_insert, mem_union] at heA
  rcases heA with rfl | hup | hlo
  · rfl
  · exact absurd he1 (disjoint_left.mp hdisj (OrderedTree.mem_inducedEdgeFinset_iff.mp hup).2.1)
  · exact absurd he2 (disjoint_right.mp hdisj (OrderedTree.mem_inducedEdgeFinset_iff.mp hlo).2.2)

private theorem bipartitionEdge_map_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ OrderedTree.nonSingletonTubes τ) :
    (t.map f).bipartitionEdge (OrderedTree.mapTubing f τ) (A.image f) =
      Prod.map f f (t.bipartitionEdge τ A) := by
  have hAt := hτ.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1
  have hAf : A.image f ∈ OrderedTree.nonSingletonTubes (OrderedTree.mapTubing f τ) := by
    rw [OrderedTree.mem_nonSingletonTubes_iff]
    exact ⟨OrderedTree.mem_mapTubing_iff.mpr ⟨A, (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1,
      rfl⟩, by rw [card_image_of_injOn (hf.mono hAt.subset_vertexFinset)]
               exact (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩
  have hspec := OrderedTree.bipartitionEdge_spec ht hτ hA
  symm
  refine eq_bipartitionEdge_of_cross (OrderedTree.isDistinctLabels_map_of_injOn ht hf)
    (OrderedTree.isBinaryTubing_mapTubing hf hτ) hAf ?_ ?_ ?_
  · rw [OrderedTree.inducedEdgeFinset_map_image hf hAt.subset_vertexFinset]
    exact mem_image_of_mem (Prod.map f f) hspec.1
  · rw [OrderedTree.lowerPart_map_image ht hf hτ hA]; exact mem_image_of_mem f hspec.2.2.1
  · rw [OrderedTree.upperPart_map_image ht hf hτ hA]; exact mem_image_of_mem f hspec.2.2.2.1

private theorem isOddInsertionTubing_mapTubing_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : OrderedTree α} (ht : t.IsDistinctLabels) {f : α → β}
    (hf : Set.InjOn f (t.vertexFinset : Set α)) {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) :
    IsOddInsertionTubing (t.map f) (OrderedTree.mapTubing f τ) ↔ IsOddInsertionTubing t τ := by
  have hτf := OrderedTree.isBinaryTubing_mapTubing hf hτ
  simp only [isOddInsertionTubing_def, hτ, hτf, true_and]
  constructor
  · intro h A hA
    have hAt := hτ.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1
    have hAf : A.image f ∈ OrderedTree.nonSingletonTubes (OrderedTree.mapTubing f τ) := by
      rw [OrderedTree.mem_nonSingletonTubes_iff]
      exact ⟨OrderedTree.mem_mapTubing_iff.mpr ⟨A, (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1,
        rfl⟩, by rw [card_image_of_injOn (hf.mono hAt.subset_vertexFinset)]
                 exact (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩
    have hA' := h (A.image f) hAf
    rwa [bipartitionEdge_map_image ht hf hτ hA, Prod.map_snd,
      vertexDepth_inducedSubtree_map_image ht hf hAt
        (OrderedTree.mem_inducedEdgeFinset_iff.mp
          (OrderedTree.bipartitionEdge_spec ht hτ hA).1).2.2] at hA'
  · intro h B hB
    obtain ⟨hBτ, hBc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hB
    obtain ⟨A, hAτ, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hBτ
    have hAt := hτ.isTube hAτ
    rw [card_image_of_injOn (hf.mono hAt.subset_vertexFinset)] at hBc
    have hA := OrderedTree.mem_nonSingletonTubes_iff.mpr ⟨hAτ, hBc⟩
    rw [bipartitionEdge_map_image ht hf hτ hA, Prod.map_snd,
      vertexDepth_inducedSubtree_map_image ht hf hAt
        (OrderedTree.mem_inducedEdgeFinset_iff.mp
          (OrderedTree.bipartitionEdge_spec ht hτ hA).1).2.2]
    exact h A hA

private theorem inducedEdgeFinset_graftAtSlot_left {α : Type*} [DecidableEq α]
    {t₁ t₂ : OrderedTree α} (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ)
    {A : Finset α} (hA : A ⊆ t₁.vertexFinset) :
    (t₂.graftAtSlot pos t₁).inducedEdgeFinset A = t₁.inducedEdgeFinset A := by
  ext ⟨a, b⟩
  simp only [OrderedTree.mem_inducedEdgeFinset_iff, OrderedTree.edgeFinset_graftAtSlot,
    mem_insert, mem_union, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha, hb⟩ ↦ ⟨?_, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨Or.inr (Or.inl h), ha, hb⟩⟩
  rcases h with ⟨rfl, rfl⟩ | h₁ | h₂
  · exact absurd (hA hb) (disjoint_right.mp hdisj
      (OrderedTree.mem_vertexFinset_iff.mpr (t₂.parentAtSlot_mem_preOrderLabels pos)))
  · exact h₁
  · exact absurd (hA ha) (disjoint_right.mp hdisj
      (OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset h₂))

private theorem inducedEdgeFinset_graftAtSlot_right {α : Type*} [DecidableEq α]
    {t₁ t₂ : OrderedTree α} (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset) (pos : ℕ)
    {A : Finset α} (hA : A ⊆ t₂.vertexFinset) :
    (t₂.graftAtSlot pos t₁).inducedEdgeFinset A = t₂.inducedEdgeFinset A := by
  ext ⟨a, b⟩
  simp only [OrderedTree.mem_inducedEdgeFinset_iff, OrderedTree.edgeFinset_graftAtSlot,
    mem_insert, mem_union, Prod.mk.injEq]
  refine ⟨fun ⟨h, ha, hb⟩ ↦ ⟨?_, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨Or.inr (Or.inr h), ha, hb⟩⟩
  rcases h with ⟨rfl, rfl⟩ | h₁ | h₂
  · exact absurd (hA ha) (disjoint_left.mp hdisj t₁.label_mem_vertexFinset)
  · exact absurd (hA ha) (disjoint_left.mp hdisj
      (OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset h₁))
  · exact h₂

private theorem isOddInsertionTubing_graftAtSlot_iff {α : Type*} [DecidableEq α]
    {t₁ t₂ : OrderedTree α} {τ₁ τ₂ : Finset (Finset α)}
    (ht₁ : t₁.IsDistinctLabels) (ht₂ : t₂.IsDistinctLabels)
    (hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset)
    (hτ₁ : t₁.IsBinaryTubing τ₁) (hτ₂ : t₂.IsBinaryTubing τ₂)
    {pos : ℕ} (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t₂.slotCount) :
    IsOddInsertionTubing (t₂.graftAtSlot pos t₁) (OrderedTree.graftTubing t₂ t₁ τ₂ τ₁) ↔
      IsOddInsertionTubing t₁ τ₁ ∧ IsOddInsertionTubing t₂ τ₂ ∧ Odd pos := by
  set t := t₂.graftAtSlot pos t₁
  set τ := OrderedTree.graftTubing t₂ t₁ τ₂ τ₁
  have hg := OrderedTree.isBinaryTubing_graftAtSlot ht₁ ht₂ hdisj hτ₁ hτ₂ hp₁ hp₂
  have ht_dist : t.IsDistinctLabels := hg.1
  have hτ_bin : t.IsBinaryTubing τ := hg.2.1
  have hV_eq : t.vertexFinset = t₁.vertexFinset ∪ t₂.vertexFinset :=
    OrderedTree.vertexFinset_graftAtSlot t₂ pos t₁
  have hpar_mem : t₂.parentAtSlot pos ∈ t₂.vertexFinset :=
    OrderedTree.mem_vertexFinset_iff.mpr (t₂.parentAtSlot_mem_preOrderLabels pos)
  have hV_ns : t.vertexFinset ∈ OrderedTree.nonSingletonTubes τ := by
    rw [OrderedTree.mem_nonSingletonTubes_iff]
    refine ⟨hτ_bin.vertexFinset_mem, ?_⟩
    rw [hV_eq, card_union_of_disjoint hdisj]
    have h1 := t₁.vertexFinset_nonempty.card_pos; have h2 := t₂.vertexFinset_nonempty.card_pos
    omega
  have htop_edge : t.bipartitionEdge τ t.vertexFinset = (t₁.label, t₂.parentAtSlot pos) := by
    symm
    refine eq_bipartitionEdge_of_cross ht_dist hτ_bin hV_ns ?_ ?_ ?_
    · rw [OrderedTree.mem_inducedEdgeFinset_iff, OrderedTree.edgeFinset_graftAtSlot, hV_eq]
      exact ⟨mem_insert_self _ _, mem_union_left _ t₁.label_mem_vertexFinset,
        mem_union_right _ hpar_mem⟩
    · rw [hg.2.2.2]; exact t₁.label_mem_vertexFinset
    · rw [hg.2.2.1]; exact hpar_mem
  have htop_depth :
      vertexDepth (t.inducedSubtree t.vertexFinset) (t.bipartitionEdge τ t.vertexFinset).2 =
        slotParentDepth t₂ pos := by
    rw [htop_edge, vertexDepth_inducedSubtree_vertexFinset ht_dist
        (by rw [hV_eq]; exact mem_union_right _ hpar_mem),
      vertexDepth_graftAtSlot_right ht₁ ht₂ hdisj pos hpar_mem, vertexDepth_parentAtSlot ht₂ pos]
  have hleft_depth : ∀ A ∈ OrderedTree.nonSingletonTubes τ₁,
      vertexDepth (t.inducedSubtree A) (t.bipartitionEdge τ A).2 =
        vertexDepth (t₁.inducedSubtree A) (t₁.bipartitionEdge τ₁ A).2 := fun A hA ↦ by
    have hAt₁ := hτ₁.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1
    have hA_ns : A ∈ OrderedTree.nonSingletonTubes τ :=
      OrderedTree.mem_nonSingletonTubes_iff.mpr
        ⟨OrderedTree.mem_graftTubing_iff.mpr
          (Or.inr (Or.inl (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1)),
          (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩
    have hind := inducedEdgeFinset_graftAtSlot_left hdisj pos hAt₁.subset_vertexFinset
    have hspec := OrderedTree.bipartitionEdge_spec ht₁ hτ₁ hA
    have hedge : t.bipartitionEdge τ A = t₁.bipartitionEdge τ₁ A := by
      symm
      refine eq_bipartitionEdge_of_cross ht_dist hτ_bin hA_ns (hind.symm ▸ hspec.1) ?_ ?_
      · rw [OrderedTree.lowerPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA]
        exact hspec.2.2.1
      · rw [OrderedTree.upperPart_graftTubing_of_mem_left ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA]
        exact hspec.2.2.2.1
    rw [hedge]
    exact vertexDepth_inducedSubtree_eq_of_inducedEdgeFinset_eq ht_dist ht₁
      (hτ_bin.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA_ns).1) hAt₁ hind
      (OrderedTree.mem_inducedEdgeFinset_iff.mp hspec.1).2.2
  have hright_depth : ∀ A ∈ OrderedTree.nonSingletonTubes τ₂,
      vertexDepth (t.inducedSubtree A) (t.bipartitionEdge τ A).2 =
        vertexDepth (t₂.inducedSubtree A) (t₂.bipartitionEdge τ₂ A).2 := fun A hA ↦ by
    have hAt₂ := hτ₂.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1
    have hA_ns : A ∈ OrderedTree.nonSingletonTubes τ :=
      OrderedTree.mem_nonSingletonTubes_iff.mpr
        ⟨OrderedTree.mem_graftTubing_iff.mpr
          (Or.inr (Or.inr (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1)),
          (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩
    have hind := inducedEdgeFinset_graftAtSlot_right hdisj pos hAt₂.subset_vertexFinset
    have hspec := OrderedTree.bipartitionEdge_spec ht₂ hτ₂ hA
    have hedge : t.bipartitionEdge τ A = t₂.bipartitionEdge τ₂ A := by
      symm
      refine eq_bipartitionEdge_of_cross ht_dist hτ_bin hA_ns (hind.symm ▸ hspec.1) ?_ ?_
      · rw [OrderedTree.lowerPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA]
        exact hspec.2.2.1
      · rw [OrderedTree.upperPart_graftTubing_of_mem_right ht₁ ht₂ hdisj hτ₁ hτ₂ pos hA]
        exact hspec.2.2.2.1
    rw [hedge]
    exact vertexDepth_inducedSubtree_eq_of_inducedEdgeFinset_eq ht_dist ht₂
      (hτ_bin.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hA_ns).1) hAt₂ hind
      (OrderedTree.mem_inducedEdgeFinset_iff.mp hspec.1).2.2
  simp only [isOddInsertionTubing_def, hτ_bin, hτ₁, hτ₂, true_and]
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_, ?_⟩
    · rw [← hleft_depth A hA]
      exact h A (OrderedTree.mem_nonSingletonTubes_iff.mpr
        ⟨OrderedTree.mem_graftTubing_iff.mpr
          (Or.inr (Or.inl (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1)),
          (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩)
    · rw [← hright_depth A hA]
      exact h A (OrderedTree.mem_nonSingletonTubes_iff.mpr
        ⟨OrderedTree.mem_graftTubing_iff.mpr
          (Or.inr (Or.inr (OrderedTree.mem_nonSingletonTubes_iff.mp hA).1)),
          (OrderedTree.mem_nonSingletonTubes_iff.mp hA).2⟩)
    · exact (odd_iff_even_slotParentDepth t₂ hp₁ hp₂).mpr (htop_depth ▸ h t.vertexFinset hV_ns)
  · rintro ⟨h₁, h₂, hodd⟩ A hA
    obtain ⟨hAτ, hAc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hA
    rcases OrderedTree.mem_graftTubing_iff.mp hAτ with rfl | hA₁ | hA₂
    · rw [← hV_eq, htop_depth]; exact (odd_iff_even_slotParentDepth t₂ hp₁ hp₂).mp hodd
    · have hA₁' := OrderedTree.mem_nonSingletonTubes_iff.mpr ⟨hA₁, hAc⟩
      rw [hleft_depth A hA₁']; exact h₁ A hA₁'
    · have hA₂' := OrderedTree.mem_nonSingletonTubes_iff.mpr ⟨hA₂, hAc⟩
      rw [hright_depth A hA₂']; exact h₂ A hA₂'

/-- Grafting characterization of odd-insertion tubings (Section 3.1.3): under
`OrderedTree.planeBinaryTubingGraftEquiv n hn p`, the grafted tubing is an odd-insertion tubing iff
both component tubings are odd-insertion tubings and the insertion slot `p.2.2.2.1` is odd. -/
theorem isOddInsertionTubing_graftEquiv_iff {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
    IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes ↔
      IsOddInsertionTubing p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ∧
      IsOddInsertionTubing p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes ∧
      Odd p.2.2.2.1 := by
  intro x
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graftEquiv_mapped_subtrees hn p
  have hp₁ : 1 ≤ p.2.2.2.1 := (mem_Icc.mp p.2.2.2.2).1
  have hp₂ : p.2.2.2.1 ≤
      (p.2.2.1.tree.indexPreOrder.map
        (OrderedTree.planeBinaryTubingGraftRightMap p)).slotCount := by
    rw [OrderedTree.slotCount_map, OrderedTree.slotCount_indexPreOrder,
      OrderedTree.slotCount_def, p.2.2.1.nodeCount_tree]
    exact (mem_Icc.mp p.2.2.2.2).2
  rw [← hs_tubing, ← hs_graft,
    isOddInsertionTubing_graftAtSlot_iff hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin hp₁ hp₂,
    isOddInsertionTubing_mapTubing_iff p.2.1.tree.isDistinctLabels_indexPreOrder
      (OrderedTree.planeBinaryTubingGraft_injOn_left p) p.2.1.tubing.isBinaryTubing,
    isOddInsertionTubing_mapTubing_iff p.2.2.1.tree.isDistinctLabels_indexPreOrder
      (OrderedTree.planeBinaryTubingGraft_injOn_right p) p.2.2.1.tubing.isBinaryTubing]

/-- Section 3.1.3 combinatorial odd-insertion anomalous dimension summing compatible labelings over
all odd-insertion plane binary tubings. -/
noncomputable def oddTubingGamma {m : ℕ} (a : Fin m → ℕ) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with
        IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
      compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ)

/-- Section 3.1.3 combinatorial odd-insertion outer-label series $L_j^{\mathrm{odd}}(x)$. -/
noncomputable def oddTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with
        IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
      approxOuterCount a j x : ℚ)

theorem oddTubingGamma_def {m : ℕ} (a : Fin m → ℕ) :
    oddTubingGamma a = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := by rfl

theorem oddTubingOuter_def {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    oddTubingOuter a j = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
        approxOuterCount a j x : ℚ) := by rfl

@[simp]
theorem coeff_oddTubingGamma {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff n (oddTubingGamma a) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := coeff_mk n _

@[simp]
theorem coeff_oddTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) (n : ℕ) :
    coeff n (oddTubingOuter a j) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
        approxOuterCount a j x : ℚ) := coeff_mk n _

private theorem isOddInsertionTubing_default_one :
    IsOddInsertionTubing (default : OrderedTree.PlaneBinaryTubing 1).tree.indexPreOrder
      (default : OrderedTree.PlaneBinaryTubing 1).tubing.tubes := by
  refine ⟨(default : OrderedTree.PlaneBinaryTubing 1).tubing.isBinaryTubing, fun A hA ↦ ?_⟩
  obtain ⟨hAτ, hAc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hA
  have hcard := card_le_card
    ((default : OrderedTree.PlaneBinaryTubing 1).tubing.isBinaryTubing.isTube
      hAτ).subset_vertexFinset
  rw [OrderedTree.card_vertexFinset_of_isDistinctLabels
    (default : OrderedTree.PlaneBinaryTubing 1).tree.isDistinctLabels_indexPreOrder,
    OrderedTree.nodeCount_indexPreOrder,
    (default : OrderedTree.PlaneBinaryTubing 1).nodeCount_tree] at hcard
  omega

/-- Section 3.1.3: the odd-insertion compatible-labeling series `(oddTubingGamma a,
oddTubingOuter a)` solves the $m$-parameter odd-insertion nonlinear differential system
`IsOddSolution`. -/
theorem isOddSolution_oddTubing {m : ℕ} (a : Fin m → ℕ) :
    IsOddSolution (fun j ↦ (a j : ℚ)) (oddTubingGamma a) (oddTubingOuter a) := by
  classical
  have hbase := approx_filtered_gamma_and_stage a
    (fun {n} (x : OrderedTree.PlaneBinaryTubing n) ↦
      IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes)
    isOddInsertionTubing_default_one (oddTubingGamma a) (oddTubingOuter a)
    (coeff_oddTubingGamma a) (coeff_oddTubingOuter a)
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun j ↦ ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp [coeff_zero_eq_constantCoeff, hbase.1]
  · rw [coeff_oddTubingOuter, mul_assoc, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r s ↦
        coeff r (oddTubingGamma a) *
          coeff s (eulerOp (X + ∑ i : Fin m with i ≤ j, oddTubingOuter a i)),
      sum_range_succ, range_one, sum_singleton]
    simp [approxOuterCount_def, coeff_zero_eq_constantCoeff]
  · have hn : 2 ≤ n + 2 := by omega
    rw [coeff_oddTubingOuter, mul_assoc, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r s ↦
        coeff r (oddTubingGamma a) *
          coeff s (eulerOp (X + ∑ i : Fin m with i ≤ j, oddTubingOuter a i))]
    have hIco : ∑ k ∈ range (n + 3),
          coeff k (oddTubingGamma a) *
            coeff (n + 2 - k) (eulerOp (X + ∑ i : Fin m with i ≤ j, oddTubingOuter a i)) =
        ∑ i ∈ Finset.Ico 1 (n + 2),
          coeff (n + 2 - i) (oddTubingGamma a) *
            ((i : ℚ) * coeff i (X + ∑ r : Fin m with r ≤ j, oddTubingOuter a r)) := by
      have hsplit : range (n + 3) = insert 0 (insert (n + 2) (Finset.Ico 1 (n + 2))) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have h0 : coeff 0 (oddTubingGamma a) = 0 := by rw [coeff_zero_eq_constantCoeff, hbase.1]
      rw [h0, zero_mul, zero_add, Nat.sub_self, coeff_eulerOp, Nat.cast_zero, zero_mul, mul_zero,
        zero_add]
      refine sum_bij (fun k _ ↦ n + 2 - k)
        (fun k hk ↦ mem_Ico.mpr ⟨by have := mem_Ico.mp hk; omega,
          by have := mem_Ico.mp hk; omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by have := mem_Ico.mp hk₁; have := mem_Ico.mp hk₂; omega)
        (fun i hi ↦ ⟨n + 2 - i, mem_Ico.mpr ⟨by have := mem_Ico.mp hi; omega,
          by have := mem_Ico.mp hi; omega⟩, by have := mem_Ico.mp hi; omega⟩)
        (fun k hk ↦ by rw [Nat.sub_sub_self (by have := mem_Ico.mp hk; omega), coeff_eulerOp])
    rw [hIco]
    have hrhs : (a j : ℚ) * ∑ i ∈ Finset.Ico 1 (n + 2),
          coeff (n + 2 - i) (oddTubingGamma a) *
            ((i : ℚ) * coeff i (X + ∑ r : Fin m with r ≤ j, oddTubingOuter a r)) =
        ((∑ i ∈ Finset.Ico 1 (n + 2),
          (∑ x₁ : OrderedTree.PlaneBinaryTubing (n + 2 - i) with
              IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes,
            compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes) *
          (∑ x₂ : OrderedTree.PlaneBinaryTubing i with
              IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes,
            approxStageCount a j x₂) * i * a j : ℕ) : ℚ) := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [coeff_oddTubingGamma, hbase.2.2.2 j (mem_Ico.mp hi).1]; push_cast; ring
    rw [hrhs, ← Nat.cast_sum]; congr 1
    let e := OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn
    have hsum_e : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2) with
          IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
          approxOuterCount a j x =
        ∑ p : (i : Finset.Ico 1 (n + 2)) × OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if IsOddInsertionTubing (e p).tree.indexPreOrder (e p).tubing.tubes then
            approxOuterCount a j (e p) else 0 := by
      rw [sum_filter]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_sigma, ← sum_coe_sort (Finset.Ico 1 (n + 2))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ i.1 := (mem_Ico.mp i.2).1
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (x₁ : OrderedTree.PlaneBinaryTubing (n + 2 - i.1))
        (x₂ : OrderedTree.PlaneBinaryTubing i.1),
        (∑ pos : Finset.Icc 1 (2 * i.1 - 1),
          if IsOddInsertionTubing (e ⟨i, x₁, x₂, pos⟩).tree.indexPreOrder
              (e ⟨i, x₁, x₂, pos⟩).tubing.tubes then
            approxOuterCount a j (e ⟨i, x₁, x₂, pos⟩) else 0) =
        if IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes ∧
            IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes then
          i.1 * (a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
            approxStageCount a j x₂)
        else 0 := fun x₁ x₂ ↦ by
      have hterm : ∀ pos : Finset.Icc 1 (2 * i.1 - 1),
          (if IsOddInsertionTubing (e ⟨i, x₁, x₂, pos⟩).tree.indexPreOrder
              (e ⟨i, x₁, x₂, pos⟩).tubing.tubes then
            approxOuterCount a j (e ⟨i, x₁, x₂, pos⟩) else 0) =
          if IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes ∧
              IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes then
            (if Odd pos.1 then
              a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
                approxStageCount a j x₂ else 0)
          else 0 := fun pos ↦ by
        have hiff := isOddInsertionTubing_graftEquiv_iff hn ⟨i, x₁, x₂, pos⟩
        rw [approxOuterCount_graftEquiv a j hn ⟨i, x₁, x₂, pos⟩]
        by_cases h12 : IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes ∧
            IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes
        · by_cases hodd : Odd pos.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨h12.1, h12.2, hodd⟩) h,
              ite_eq_left_iff.mpr fun h ↦ absurd h12 h, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).2.2 hodd,
              ite_eq_left_iff.mpr fun h ↦ absurd h12 h, ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨(hiff.mp h).1, (hiff.mp h).2.1⟩ h12,
            ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      simp_rw [hterm]
      by_cases h12 : IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes ∧
          IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
        have hsum_pos : (∑ pos : Finset.Icc 1 (2 * i.1 - 1),
            if IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes ∧
                IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes then
              (if Odd pos.1 then
                a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
                  approxStageCount a j x₂ else 0)
            else 0) =
            ∑ pos : Finset.Icc 1 (2 * i.1 - 1) with Odd pos.1,
              a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
                approxStageCount a j x₂ := by
          rw [sum_filter]
          exact sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd h12 h
        rw [hsum_pos, sum_const, smul_eq_mul]
        congr 1
        have hcard : (univ.filter fun pos : Finset.Icc 1 (2 * i.1 - 1) ↦ Odd pos.1).card =
            ((Finset.Icc 1 (2 * i.1 - 1)).filter Odd).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, mem_filter.mpr ⟨hk, (mem_filter.mp h).2⟩⟩
              invFun := fun ⟨k, hk⟩ ↦
                ⟨⟨k, (mem_filter.mp hk).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [hcard, approx_card_filter_odd_Icc hi1]
      · simp [h12]
    simp_rw [hinner]
    rw [sum_mul, sum_mul, sum_mul, sum_filter]
    refine sum_congr rfl fun x₁ _ ↦ ?_
    by_cases h₁ : IsOddInsertionTubing x₁.tree.indexPreOrder x₁.tubing.tubes
    · simp only [h₁, true_and, ↓reduceIte]
      rw [sum_filter, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun x₂ _ ↦ ?_; split_ifs <;> ring
    · simp [h₁]

/-- Section 3.1.3 identification: `oddTubingGamma a = oddAnomalousDim`. -/
theorem oddTubingGamma_eq_oddAnomalousDim {m : ℕ} (a : Fin m → ℕ) :
    oddTubingGamma a = oddAnomalousDim (fun j ↦ (a j : ℚ)) :=
  (eq_oddAnomalousDim_of_isOddSolution (isOddSolution_oddTubing a)).1

/-- Section 3.1.3 outer-label identification: `oddTubingOuter a = oddOuterSeries`. -/
theorem oddTubingOuter_eq_oddOuterSeries {m : ℕ} (a : Fin m → ℕ) :
    oddTubingOuter a = oddOuterSeries (fun j ↦ (a j : ℚ)) :=
  (eq_oddAnomalousDim_of_isOddSolution (isOddSolution_oddTubing a)).2

/-- Section 3.1.3 specialization ($m = 1, a_1 = 1$, OEIS A088716): for every `n`, the number of
odd-insertion plane binary tubings on `n` vertices equals `[x^n] oddAnomalousDim_one`. -/
theorem card_planeBinaryTubing_isOddInsertion_eq_coeff_oddAnomalousDim_one (n : ℕ) :
    (Fintype.card {x : OrderedTree.PlaneBinaryTubing n //
        IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes} : ℝ) =
      coeff n oddAnomalousDim_one := by
  have h := congrArg (coeff n) (oddTubingGamma_eq_oddAnomalousDim (![1] : Fin 1 → ℕ))
  rw [coeff_oddTubingGamma, coeff_oddAnomalousDim, ← Nat.cast_sum] at h
  have hsum : (∑ x : OrderedTree.PlaneBinaryTubing n with
      IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes,
      compatibleLabelingCount (![1] : Fin 1 → ℕ) x.tree.indexPreOrder x.tubing.tubes) =
      Fintype.card {x : OrderedTree.PlaneBinaryTubing n //
        IsOddInsertionTubing x.tree.indexPreOrder x.tubing.tubes} := by
    rw [sum_congr rfl fun x _ ↦ approx_compatibleLabelingCount_unit
      x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing,
      sum_const, smul_eq_mul, mul_one, Fintype.card_subtype]
  rw [hsum] at h
  have hreal := congrArg (Rat.castHom ℝ) h
  rw [map_oddAnomalousDimCoeff] at hreal
  have hcast : (fun i : Fin 1 ↦ (Rat.castHom ℝ) (((![1] : Fin 1 → ℕ) i : ℚ))) =
      (![(1 : ℝ)] : Fin 1 → ℝ) := by ext i; fin_cases i; simp
  rw [hcast, ← coeff_oddAnomalousDim, ← oddAnomalousDim_one_def] at hreal
  simpa using hreal

end OddInsertionTubings

/-! ### 2. Chord / Leaf-Tubing Combinatorics and Factorization (Section 3.1.3) -/

section ChordLeafTubings

/-- Grafting characterization of leaf tubings (Section 3.1.3): under
`OrderedTree.planeBinaryTubingGraftEquiv n hn p`, the grafted tubing is a leaf tubing iff the
inserted left subtree is a single vertex (`p.1.1 = n - 1`) and the right component tubing is a leaf
tubing. -/
theorem isLeafTubing_graftEquiv_iff {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
    x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes ↔
      p.1.1 = n - 1 ∧ p.2.2.1.tree.indexPreOrder.IsLeafTubing p.2.2.1.tubing.tubes := by
  intro x
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graftEquiv_mapped_subtrees hn p
  have hi_lt : p.1.1 < n := (mem_Ico.mp p.1.2).2
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have hlower_right : ∀ B ∈ OrderedTree.nonSingletonTubes p.2.2.1.tubing.tubes,
      (x.tree.indexPreOrder.lowerPart x.tubing.tubes
          (B.image (OrderedTree.planeBinaryTubingGraftRightMap p))).card =
        (p.2.2.1.tree.indexPreOrder.lowerPart p.2.2.1.tubing.tubes B).card := fun B hB ↦ by
    have hBt := p.2.2.1.tubing.isBinaryTubing.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hB).1
    have hBimg_ns : B.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        OrderedTree.nonSingletonTubes
          (OrderedTree.mapTubing (OrderedTree.planeBinaryTubingGraftRightMap p)
            p.2.2.1.tubing.tubes) := by
      rw [OrderedTree.mem_nonSingletonTubes_iff]
      exact ⟨OrderedTree.mem_mapTubing_iff.mpr
        ⟨B, (OrderedTree.mem_nonSingletonTubes_iff.mp hB).1, rfl⟩,
        by rw [card_image_of_injOn (hinj₂.mono hBt.subset_vertexFinset)]
           exact (OrderedTree.mem_nonSingletonTubes_iff.mp hB).2⟩
    rw [← hs_tubing, ← hs_graft,
      OrderedTree.lowerPart_graftTubing_of_mem_right hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin
        p.2.2.2.1 hBimg_ns,
      OrderedTree.lowerPart_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
        p.2.2.1.tubing.isBinaryTubing hB,
      card_image_of_injOn (hinj₂.mono
        ((OrderedTree.upperPart_and_lowerPart_spec p.2.2.1.tree.isDistinctLabels_indexPreOrder
          p.2.2.1.tubing.isBinaryTubing hB).2.2.2.1.subset.trans hBt.subset_vertexFinset))]
  constructor
  · intro hx
    have hV_ns : x.tree.indexPreOrder.vertexFinset ∈
        OrderedTree.nonSingletonTubes x.tubing.tubes := by
      rw [OrderedTree.mem_nonSingletonTubes_iff]
      refine ⟨x.tubing.isBinaryTubing.vertexFinset_mem, ?_⟩
      rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
        OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree]
      exact hn
    have htop := hx.lowerPart_card_eq_one hV_ns
    rw [(approxOuterParts_graftEquiv hn p).2, card_image_of_injOn hinj₁,
      OrderedTree.card_vertexFinset_of_isDistinctLabels p.2.1.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.nodeCount_indexPreOrder, p.2.1.nodeCount_tree] at htop
    refine ⟨by omega, (OrderedTree.isLeafTubing_def _ _).mpr
      ⟨p.2.2.1.tubing.isBinaryTubing, fun B hB ↦ ?_⟩⟩
    have hBt := p.2.2.1.tubing.isBinaryTubing.isTube (OrderedTree.mem_nonSingletonTubes_iff.mp hB).1
    have hB_ns : B.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        OrderedTree.nonSingletonTubes x.tubing.tubes := by
      rw [OrderedTree.mem_nonSingletonTubes_iff, ← hs_tubing, OrderedTree.mem_graftTubing_iff]
      exact ⟨Or.inr (Or.inr (OrderedTree.mem_mapTubing_iff.mpr
        ⟨B, (OrderedTree.mem_nonSingletonTubes_iff.mp hB).1, rfl⟩)),
        by rw [card_image_of_injOn (hinj₂.mono hBt.subset_vertexFinset)]
           exact (OrderedTree.mem_nonSingletonTubes_iff.mp hB).2⟩
    rw [← hlower_right B hB]; exact hx.lowerPart_card_eq_one hB_ns
  · rintro ⟨hi_eq, h₂⟩
    refine (OrderedTree.isLeafTubing_def _ _).mpr ⟨x.tubing.isBinaryTubing, fun A hA ↦ ?_⟩
    obtain ⟨hAτ, hAc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hA
    rw [← hs_tubing] at hAτ
    rcases OrderedTree.mem_graftTubing_iff.mp hAτ with rfl | hA₁ | hA₂
    · rw [← OrderedTree.vertexFinset_graftAtSlot, hs_graft, (approxOuterParts_graftEquiv hn p).2,
        card_image_of_injOn hinj₁,
        OrderedTree.card_vertexFinset_of_isDistinctLabels p.2.1.tree.isDistinctLabels_indexPreOrder,
        OrderedTree.nodeCount_indexPreOrder, p.2.1.nodeCount_tree]
      omega
    · have hcard := card_le_card (hs₁_bin.isTube hA₁).subset_vertexFinset
      rw [OrderedTree.card_vertexFinset_of_isDistinctLabels hs₁_dist, OrderedTree.nodeCount_map,
        OrderedTree.nodeCount_indexPreOrder, p.2.1.nodeCount_tree] at hcard
      omega
    · obtain ⟨B, hBτ, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hA₂
      rw [card_image_of_injOn (hinj₂.mono (p.2.2.1.tubing.isBinaryTubing.isTube
        hBτ).subset_vertexFinset)] at hAc
      have hB := OrderedTree.mem_nonSingletonTubes_iff.mpr ⟨hBτ, hAc⟩
      rw [hlower_right B hB]; exact h₂.lowerPart_card_eq_one hB

/-- Non-vacuity and separation witness (Section 3.1.3): on the `3`-vertex ladder
`(OrderedTree.ladderTree 2).indexPreOrder`, there exists an odd-insertion tubing that is not a leaf
tubing, and a leaf tubing that is not an odd-insertion tubing. -/
theorem exists_isOddInsertionTubing_and_not_isOddInsertionTubing :
    (∃ τ : Finset (Finset ℕ),
        IsOddInsertionTubing (OrderedTree.ladderTree 2).indexPreOrder τ ∧
          ¬ (OrderedTree.ladderTree 2).indexPreOrder.IsLeafTubing τ) ∧
    (∃ τ : Finset (Finset ℕ),
        (OrderedTree.ladderTree 2).indexPreOrder.IsLeafTubing τ ∧
          ¬ IsOddInsertionTubing (OrderedTree.ladderTree 2).indexPreOrder τ) := by
  have h2 : 2 ≤ 2 := le_rfl
  have h3 : 2 ≤ 3 := by omega
  let x₁ : OrderedTree.PlaneBinaryTubing 1 := default
  have hx₁_leaf : x₁.tree.indexPreOrder.IsLeafTubing x₁.tubing.tubes := by
    refine (OrderedTree.isLeafTubing_def _ _).mpr ⟨x₁.tubing.isBinaryTubing, fun A hA ↦ ?_⟩
    obtain ⟨hAτ, hAc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hA
    have hcard := card_le_card (x₁.tubing.isBinaryTubing.isTube hAτ).subset_vertexFinset
    rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x₁.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.nodeCount_indexPreOrder, x₁.nodeCount_tree] at hcard
    omega
  let p₂ : (i : Finset.Ico 1 2) × OrderedTree.PlaneBinaryTubing (2 - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1) :=
    ⟨⟨1, by decide⟩, x₁, x₁, ⟨1, by decide⟩⟩
  let x₂ := OrderedTree.planeBinaryTubingGraftEquiv 2 h2 p₂
  have hx₂_tree : x₂.tree = OrderedTree.ladderTree 1 := by
    rw [OrderedTree.planeBinaryTubingGraftEquiv_tree]; rfl
  have hx₂_odd : IsOddInsertionTubing x₂.tree.indexPreOrder x₂.tubing.tubes :=
    (isOddInsertionTubing_graftEquiv_iff h2 p₂).mpr
      ⟨isOddInsertionTubing_default_one, isOddInsertionTubing_default_one, show Odd 1 by decide⟩
  have hx₂_leaf : x₂.tree.indexPreOrder.IsLeafTubing x₂.tubing.tubes :=
    (isLeafTubing_graftEquiv_iff h2 p₂).mpr ⟨rfl, hx₁_leaf⟩
  let pA : (i : Finset.Ico 1 3) × OrderedTree.PlaneBinaryTubing (3 - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1) :=
    ⟨⟨1, by decide⟩, x₂, x₁, ⟨1, by decide⟩⟩
  let xA := OrderedTree.planeBinaryTubingGraftEquiv 3 h3 pA
  have hxA_tree : xA.tree = OrderedTree.ladderTree 2 := by
    rw [OrderedTree.planeBinaryTubingGraftEquiv_tree]; dsimp only [pA, x₁]; rw [hx₂_tree]; rfl
  have hxA_odd : IsOddInsertionTubing xA.tree.indexPreOrder xA.tubing.tubes :=
    (isOddInsertionTubing_graftEquiv_iff h3 pA).mpr
      ⟨hx₂_odd, isOddInsertionTubing_default_one, show Odd 1 by decide⟩
  have hxA_notLeaf : ¬ xA.tree.indexPreOrder.IsLeafTubing xA.tubing.tubes := fun hL ↦ by
    have h1 := ((isLeafTubing_graftEquiv_iff h3 pA).mp hL).1; dsimp only [pA] at h1; omega
  let pB : (i : Finset.Ico 1 3) × OrderedTree.PlaneBinaryTubing (3 - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1) :=
    ⟨⟨2, by decide⟩, x₁, x₂, ⟨2, by decide⟩⟩
  let xB := OrderedTree.planeBinaryTubingGraftEquiv 3 h3 pB
  have hxB_tree : xB.tree = OrderedTree.ladderTree 2 := by
    rw [OrderedTree.planeBinaryTubingGraftEquiv_tree]; dsimp only [pB, x₁]; rw [hx₂_tree]; rfl
  have hxB_leaf : xB.tree.indexPreOrder.IsLeafTubing xB.tubing.tubes :=
    (isLeafTubing_graftEquiv_iff h3 pB).mpr ⟨rfl, hx₂_leaf⟩
  have hxB_notOdd : ¬ IsOddInsertionTubing xB.tree.indexPreOrder xB.tubing.tubes := fun hO ↦
    absurd ((isOddInsertionTubing_graftEquiv_iff h3 pB).mp hO).2.2 (show ¬ Odd 2 by decide)
  exact ⟨⟨xA.tubing.tubes, hxA_tree ▸ hxA_odd, hxA_tree ▸ hxA_notLeaf⟩,
    ⟨xB.tubing.tubes, hxB_tree ▸ hxB_leaf, hxB_tree ▸ hxB_notOdd⟩⟩

private noncomputable def sigmaLeafTubingEquivSubtype (n : ℕ) :
    ((u : {u : OrderedTree Unit // u ∈ OrderedTree.planeTreesOfSize n}) ×
        u.1.indexPreOrder.LeafTubing) ≃
      {x : OrderedTree.PlaneBinaryTubing n //
        x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes} where
  toFun p := ⟨⟨p.1.1, p.1.2, p.2.toBinaryTubing⟩, by
    simpa only [OrderedTree.PlaneBinaryTubing.tree_mk, OrderedTree.PlaneBinaryTubing.tubing_mk,
      OrderedTree.LeafTubing.tubes_toBinaryTubing] using p.2.isLeafTubing⟩
  invFun x := ⟨⟨x.1.tree, x.1.mem_planeTreesOfSize⟩, ⟨x.1.tubing.tubes, x.2⟩⟩
  left_inv := fun ⟨_, _⟩ ↦
    Sigma.ext rfl (heq_of_eq (OrderedTree.LeafTubing.ext
      (OrderedTree.LeafTubing.tubes_toBinaryTubing _)))
  right_inv := fun ⟨_, _⟩ ↦
    Subtype.ext (OrderedTree.PlaneBinaryTubing.ext rfl
      (OrderedTree.LeafTubing.tubes_toBinaryTubing _))

private theorem sum_leafTubing_eq_sum_filter {n : ℕ}
    [DecidablePred fun x : OrderedTree.PlaneBinaryTubing n ↦
      x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes]
    (f : OrderedTree.PlaneBinaryTubing n → ℕ) :
    (∑ u ∈ (OrderedTree.planeTreesOfSize n).attach,
        ∑ τ : u.1.indexPreOrder.LeafTubing, f ⟨u.1, u.2, τ.toBinaryTubing⟩) =
      ∑ x : OrderedTree.PlaneBinaryTubing n with
          x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes, f x := by
  have h1 : (∑ u ∈ (OrderedTree.planeTreesOfSize n).attach,
      ∑ τ : u.1.indexPreOrder.LeafTubing, f ⟨u.1, u.2, τ.toBinaryTubing⟩) =
      ∑ p : (u : {u : OrderedTree Unit // u ∈ OrderedTree.planeTreesOfSize n}) ×
        u.1.indexPreOrder.LeafTubing, f ⟨p.1.1, p.1.2, p.2.toBinaryTubing⟩ := by
    rw [Fintype.sum_sigma, Finset.sum_coe_sort_eq_attach]
  rw [h1, Fintype.sum_equiv (sigmaLeafTubingEquivSubtype n)
      (fun p ↦ f ⟨p.1.1, p.1.2, p.2.toBinaryTubing⟩)
      (fun x : {x : OrderedTree.PlaneBinaryTubing n //
        x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes} ↦ f x.1)
      (fun _ ↦ by simp [sigmaLeafTubingEquivSubtype]),
    ← Finset.sum_subtype (univ.filter fun x : OrderedTree.PlaneBinaryTubing n ↦
        x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes)
      (fun x ↦ by simp)]

/-- Section 3.1.3 combinatorial chord / leaf-tubing anomalous dimension summing compatible labelings
over all leaf tubings of plane rooted trees. -/
noncomputable def chordTubingGamma {m : ℕ} (a : Fin m → ℕ) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ u ∈ OrderedTree.planeTreesOfSize n,
      ∑ τ : u.indexPreOrder.LeafTubing,
        compatibleLabelingCount a u.indexPreOrder τ.tubes : ℚ)

/-- Section 3.1.3 combinatorial chord / leaf-tubing outer-label series $L_j^{\mathrm{chord}}(x)$. -/
noncomputable def chordTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ u ∈ (OrderedTree.planeTreesOfSize n).attach,
      ∑ τ : u.1.indexPreOrder.LeafTubing,
        approxOuterCount a j ⟨u.1, u.2, τ.toBinaryTubing⟩ : ℚ)

theorem chordTubingGamma_def {m : ℕ} (a : Fin m → ℕ) :
    chordTubingGamma a = mk fun n ↦
      (∑ u ∈ OrderedTree.planeTreesOfSize n,
        ∑ τ : u.indexPreOrder.LeafTubing,
          compatibleLabelingCount a u.indexPreOrder τ.tubes : ℚ) := by rfl

theorem chordTubingOuter_def {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    chordTubingOuter a j = mk fun n ↦
      (∑ u ∈ (OrderedTree.planeTreesOfSize n).attach,
        ∑ τ : u.1.indexPreOrder.LeafTubing,
          approxOuterCount a j ⟨u.1, u.2, τ.toBinaryTubing⟩ : ℚ) := by rfl

@[simp]
theorem coeff_chordTubingGamma {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff n (chordTubingGamma a) =
      (∑ u ∈ OrderedTree.planeTreesOfSize n,
        ∑ τ : u.indexPreOrder.LeafTubing,
          compatibleLabelingCount a u.indexPreOrder τ.tubes : ℚ) := coeff_mk n _

@[simp]
theorem coeff_chordTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) (n : ℕ) :
    coeff n (chordTubingOuter a j) =
      (∑ u ∈ (OrderedTree.planeTreesOfSize n).attach,
        ∑ τ : u.1.indexPreOrder.LeafTubing,
          approxOuterCount a j ⟨u.1, u.2, τ.toBinaryTubing⟩ : ℚ) := coeff_mk n _

private theorem isLeafTubing_default_one :
    (default : OrderedTree.PlaneBinaryTubing 1).tree.indexPreOrder.IsLeafTubing
      (default : OrderedTree.PlaneBinaryTubing 1).tubing.tubes := by
  refine (OrderedTree.isLeafTubing_def _ _).mpr
    ⟨(default : OrderedTree.PlaneBinaryTubing 1).tubing.isBinaryTubing, fun A hA ↦ ?_⟩
  obtain ⟨hAτ, hAc⟩ := OrderedTree.mem_nonSingletonTubes_iff.mp hA
  have hcard := card_le_card
    ((default : OrderedTree.PlaneBinaryTubing 1).tubing.isBinaryTubing.isTube
      hAτ).subset_vertexFinset
  rw [OrderedTree.card_vertexFinset_of_isDistinctLabels
    (default : OrderedTree.PlaneBinaryTubing 1).tree.isDistinctLabels_indexPreOrder,
    OrderedTree.nodeCount_indexPreOrder,
    (default : OrderedTree.PlaneBinaryTubing 1).nodeCount_tree] at hcard
  omega

/-- Section 3.1.3: the leaf-tubing compatible-labeling series `(chordTubingGamma a,
chordTubingOuter a)` solves the $m$-parameter chord / leaf-tubing linear differential system
`IsChordSolution`. -/
theorem isChordSolution_chordTubing {m : ℕ} (a : Fin m → ℕ) :
    IsChordSolution (fun j ↦ (a j : ℚ)) (chordTubingGamma a) (chordTubingOuter a) := by
  classical
  have hγ_fil : ∀ n, coeff n (chordTubingGamma a) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := fun n ↦ by
    rw [coeff_chordTubingGamma]
    simp_rw [← Nat.cast_sum]
    rw [← sum_leafTubing_eq_sum_filter
      (fun x ↦ compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes),
      ← Finset.sum_attach (OrderedTree.planeTreesOfSize n)]
    exact congrArg Nat.cast (sum_congr rfl fun u _ ↦ sum_congr rfl fun τ _ ↦ by
      simp [OrderedTree.LeafTubing.tubes_toBinaryTubing])
  have hL_fil : ∀ j n, coeff n (chordTubingOuter a j) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with
          x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes,
        approxOuterCount a j x : ℚ) := fun j n ↦ by
    rw [coeff_chordTubingOuter]
    simp_rw [← Nat.cast_sum]
    rw [← sum_leafTubing_eq_sum_filter (approxOuterCount a j)]
  have hbase := approx_filtered_gamma_and_stage a
    (fun {n} (x : OrderedTree.PlaneBinaryTubing n) ↦
      x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes)
    isLeafTubing_default_one (chordTubingGamma a) (chordTubingOuter a) hγ_fil hL_fil
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun j ↦ ?_⟩
  ext n
  rcases n with _ | _ | n
  · rw [hL_fil j 0]; simp [coeff_zero_eq_constantCoeff]
  · rw [hL_fil j 1, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_pointingOp]
    simp [approxOuterCount_def, coeff_zero_eq_constantCoeff, hbase.2.1]
  · have hn : 2 ≤ n + 2 := by omega
    rw [hL_fil j (n + 2), mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_pointingOp,
      hbase.2.2.2 j (Nat.succ_pos n)]
    have h2sub : (2 * ((n + 1 : ℕ) : ℚ) - 1) = ((2 * (n + 1) - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2sub, show (a j : ℚ) * (((2 * (n + 1) - 1 : ℕ) : ℚ) *
        (∑ x₂ : OrderedTree.PlaneBinaryTubing (n + 1) with
            x₂.tree.indexPreOrder.IsLeafTubing x₂.tubing.tubes,
          approxStageCount a j x₂ : ℚ)) =
        (((2 * (n + 1) - 1) * ∑ x₂ : OrderedTree.PlaneBinaryTubing (n + 1) with
            x₂.tree.indexPreOrder.IsLeafTubing x₂.tubing.tubes,
          a j * approxStageCount a j x₂ : ℕ) : ℚ) by
        rw [Nat.cast_mul, Nat.cast_sum, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun _ _ ↦ by push_cast; ring]
    rw [← Nat.cast_sum]; congr 1
    let e := OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn
    have hsum_e : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2) with
          x.tree.indexPreOrder.IsLeafTubing x.tubing.tubes,
          approxOuterCount a j x =
        ∑ p : (i : Finset.Ico 1 (n + 2)) × OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if (e p).tree.indexPreOrder.IsLeafTubing (e p).tubing.tubes then
            approxOuterCount a j (e p) else 0 := by
      rw [sum_filter]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_sigma]
    have hmem_n1 : n + 1 ∈ Finset.Ico 1 (n + 2) := mem_Ico.mpr ⟨by omega, by omega⟩
    have honly : ∀ i : Finset.Ico 1 (n + 2), i ≠ ⟨n + 1, hmem_n1⟩ →
        (∑ q : OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if (e ⟨i, q⟩).tree.indexPreOrder.IsLeafTubing (e ⟨i, q⟩).tubing.tubes then
            approxOuterCount a j (e ⟨i, q⟩) else 0) = 0 := by
      intro i hi
      refine sum_eq_zero fun ⟨x₁, x₂, pos⟩ _ ↦ ite_eq_right_iff.mpr fun hL ↦ False.elim ?_
      have h1 := ((isLeafTubing_graftEquiv_iff hn ⟨i, x₁, x₂, pos⟩).mp hL).1
      dsimp only at h1
      exact hi (Subtype.ext (show i.1 = n + 1 by omega))
    rw [Fintype.sum_eq_single ⟨n + 1, hmem_n1⟩ honly, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsub1 : n + 2 - (n + 1) = 1 := by omega
    have huniq₁ : Unique (OrderedTree.PlaneBinaryTubing (n + 2 - (n + 1))) :=
      cast (congrArg (fun k ↦ Unique (OrderedTree.PlaneBinaryTubing k)) hsub1.symm)
        OrderedTree.PlaneBinaryTubing.instUniqueOne
    rw [Fintype.sum_unique]
    have hcnt₁ : compatibleLabelingCount a (default : OrderedTree.PlaneBinaryTubing
        (n + 2 - (n + 1))).tree.indexPreOrder (default : OrderedTree.PlaneBinaryTubing
        (n + 2 - (n + 1))).tubing.tubes = 1 := by
      have : ∀ (k : ℕ) (hk : k = 1) (x : OrderedTree.PlaneBinaryTubing k),
          compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes = 1 := by
        rintro _ rfl x; exact approx_compatibleLabelingCount_one a x
      exact this _ hsub1 _
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun x₂ _ ↦ ?_
    have hterm : ∀ pos : Finset.Icc 1 (2 * (n + 1) - 1),
        (if (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩).tree.indexPreOrder.IsLeafTubing
            (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩).tubing.tubes then
          approxOuterCount a j (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩) else 0) =
        if x₂.tree.indexPreOrder.IsLeafTubing x₂.tubing.tubes then
          a j * approxStageCount a j x₂ else 0 := fun pos ↦ by
      have hiff := isLeafTubing_graftEquiv_iff hn ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩
      rw [approxOuterCount_graftEquiv a j hn ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩, hcnt₁, mul_one]
      by_cases hL : x₂.tree.indexPreOrder.IsLeafTubing x₂.tubing.tubes
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨show n + 1 = n + 2 - 1 by omega, hL⟩) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hL h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).2 hL,
          ite_eq_right_iff.mpr fun h ↦ absurd h hL]
    simp_rw [hterm]
    rw [sum_const, card_univ, Fintype.card_coe, Nat.card_Icc, smul_eq_mul]
    rw [show 2 * (n + 1) - 1 + 1 - 1 = 2 * (n + 1) - 1 by omega]
    split_ifs <;> ring

/-- Section 3.1.3 identification: `chordTubingGamma a = chordAnomalousDim`. -/
theorem chordTubingGamma_eq_chordAnomalousDim {m : ℕ} (a : Fin m → ℕ) :
    chordTubingGamma a = chordAnomalousDim (fun j ↦ (a j : ℚ)) :=
  (eq_chordAnomalousDim_of_isChordSolution (isChordSolution_chordTubing a)).1

/-- Section 3.1.3 outer-label identification: `chordTubingOuter a = chordOuterSeries`. -/
theorem chordTubingOuter_eq_chordOuterSeries {m : ℕ} (a : Fin m → ℕ) :
    chordTubingOuter a = chordOuterSeries (fun j ↦ (a j : ℚ)) :=
  (eq_chordAnomalousDim_of_isChordSolution (isChordSolution_chordTubing a)).2

private theorem admissibleWordCount_zero {m : ℕ} (a : Fin m → ℕ) :
    admissibleWordCount a 0 = 1 := by
  rw [admissibleWordCount_eq_sum_monotone]
  have huniq : Unique {j : Fin 0 → Fin m // Monotone j} :=
    { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
      uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  rw [Fintype.sum_unique]; simp

/-- Section 3.1.3 (line 652): for any leaf tubing `τ` of a plane rooted tree `u` of size `n + 1`,
every non-root vertex has root multiplicity `1` and the root has multiplicity `n + 1`, so the
number of compatible labelings is independent of both `u` and `τ` and equals
`admissibleWordCount a n`. -/
theorem compatibleLabelingCount_of_isLeafTubing {m n : ℕ} (a : Fin m → ℕ)
    {u : OrderedTree Unit} (hu : u ∈ OrderedTree.planeTreesOfSize (n + 1))
    (τ : u.indexPreOrder.LeafTubing) :
    compatibleLabelingCount a u.indexPreOrder τ.tubes = admissibleWordCount a n := by
  have ht := u.isDistinctLabels_indexPreOrder
  have hnc : u.indexPreOrder.nodeCount = n + 1 := by
    rw [OrderedTree.nodeCount_indexPreOrder, OrderedTree.mem_planeTreesOfSize_iff.mp hu]
  rw [compatibleLabelingCount_eq_prod a ht τ.isLeafTubing.isBinaryTubing,
    ← Finset.mul_prod_erase u.indexPreOrder.vertexFinset _ u.indexPreOrder.label_mem_vertexFinset,
    τ.isLeafTubing.rootMultiplicity_label_eq ht, hnc, Nat.add_sub_cancel]
  have hrest : ∏ v ∈ u.indexPreOrder.vertexFinset.erase u.indexPreOrder.label,
      admissibleWordCount a (u.indexPreOrder.rootMultiplicity τ.tubes v - 1) = 1 :=
    prod_eq_one fun v hv ↦ by
      obtain ⟨hne, hv_mem⟩ := mem_erase.mp hv
      rw [(τ.isLeafTubing.rootMultiplicity_ne_label_eq_one ht hv_mem hne).2, Nat.sub_self,
        admissibleWordCount_zero]
  rw [hrest, mul_one]

/-- Section 3.1.3 exact factorization (lines 652–654):
`[x^(n + 1)] chordTubingGamma a = admissibleWordCount a n * (2 * n - 1)‼`. -/
theorem coeff_succ_chordTubingGamma_eq_mul_doubleFactorial {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordTubingGamma a) =
      (admissibleWordCount a n : ℚ) * ((2 * n - 1 : ℕ)‼ : ℚ) := by
  rw [coeff_chordTubingGamma]
  simp_rw [← Nat.cast_sum]
  have hsum : (∑ u ∈ OrderedTree.planeTreesOfSize (n + 1),
      ∑ τ : u.indexPreOrder.LeafTubing, compatibleLabelingCount a u.indexPreOrder τ.tubes) =
      admissibleWordCount a n * (2 * n - 1)‼ := by
    calc ∑ u ∈ OrderedTree.planeTreesOfSize (n + 1),
          ∑ τ : u.indexPreOrder.LeafTubing, compatibleLabelingCount a u.indexPreOrder τ.tubes
        = ∑ u ∈ OrderedTree.planeTreesOfSize (n + 1),
            Fintype.card u.indexPreOrder.LeafTubing * admissibleWordCount a n :=
          sum_congr rfl fun u hu ↦ by
            rw [sum_congr rfl fun τ _ ↦ compatibleLabelingCount_of_isLeafTubing a hu τ,
              sum_const, card_univ, smul_eq_mul]
      _ = (∑ u ∈ OrderedTree.planeTreesOfSize (n + 1),
            Fintype.card u.indexPreOrder.LeafTubing) * admissibleWordCount a n := by rw [← sum_mul]
      _ = admissibleWordCount a n * (2 * n - 1)‼ := by
          rw [OrderedTree.sum_card_leafTubing_planeTreesOfSize_eq_doubleFactorial, mul_comm]
  rw [hsum, Nat.cast_mul]

/-- Section 3.1.3 exact factorization in terms of perfect matchings on `Fin (2 * n)` (rooted chord
diagrams with `n` chords). -/
theorem coeff_succ_chordTubingGamma_eq_mul_card_perfectMatching {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordTubingGamma a) =
      (admissibleWordCount a n : ℚ) *
        (Fintype.card (TauCeti.PerfectMatching (Fin (2 * n))) : ℚ) := by
  rw [coeff_succ_chordTubingGamma_eq_mul_doubleFactorial,
    TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))]

/-- Section 3.1.3 exact factorization in terms of orientable signed chord diagrams with `n` chords.
-/
theorem coeff_succ_chordTubingGamma_eq_mul_card_orientable_signedChordDiagram {m : ℕ}
    (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordTubingGamma a) =
      (admissibleWordCount a n : ℚ) *
        (Fintype.card {D : TauCeti.SignedChordDiagram n // D.IsOrientable} : ℚ) := by
  rw [coeff_succ_chordTubingGamma_eq_mul_doubleFactorial,
    TauCeti.card_orientable_signedChordDiagram]

/-- Section 3.1.3 exact factorization for `chordAnomalousDim`:
`[x^(n + 1)] chordAnomalousDim a = admissibleWordCount a n * (2 * n - 1)‼`. -/
theorem coeff_succ_chordAnomalousDim_eq_mul_doubleFactorial {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordAnomalousDim (fun j ↦ (a j : ℚ))) =
      (admissibleWordCount a n : ℚ) * ((2 * n - 1 : ℕ)‼ : ℚ) := by
  rw [← chordTubingGamma_eq_chordAnomalousDim, coeff_succ_chordTubingGamma_eq_mul_doubleFactorial]

/-- Section 3.1.3 exact factorization for `chordAnomalousDim` in terms of perfect matchings on
`Fin (2 * n)`. -/
theorem coeff_succ_chordAnomalousDim_eq_mul_card_perfectMatching {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordAnomalousDim (fun j ↦ (a j : ℚ))) =
      (admissibleWordCount a n : ℚ) *
        (Fintype.card (TauCeti.PerfectMatching (Fin (2 * n))) : ℚ) := by
  rw [← chordTubingGamma_eq_chordAnomalousDim,
    coeff_succ_chordTubingGamma_eq_mul_card_perfectMatching]

/-- Section 3.1.3 exact factorization for `chordAnomalousDim` in terms of orientable signed chord
diagrams with `n` chords. -/
theorem coeff_succ_chordAnomalousDim_eq_mul_card_orientable_signedChordDiagram {m : ℕ}
    (a : Fin m → ℕ) (n : ℕ) :
    coeff (n + 1) (chordAnomalousDim (fun j ↦ (a j : ℚ))) =
      (admissibleWordCount a n : ℚ) *
        (Fintype.card {D : TauCeti.SignedChordDiagram n // D.IsOrientable} : ℚ) := by
  rw [← chordTubingGamma_eq_chordAnomalousDim,
    coeff_succ_chordTubingGamma_eq_mul_card_orientable_signedChordDiagram]

end ChordLeafTubings

end Papers.arxiv_2408_15883
