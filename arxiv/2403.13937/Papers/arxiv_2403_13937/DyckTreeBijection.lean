module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "k-non-crossing trees and
   edge statistics modulo k", arXiv:2403.13937v1, https://arxiv.org/abs/2403.13937v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13937.ContourWalk

import Mathlib.Algebra.BigOperators.Fin

/-!
# Top-Down Subtree Rotation and Down-Step Residue Matching

Top-down subtree rotation on `k`-butterflies and `k`-non-crossing trees preserving node counts
while matching down-step landing height residues modulo `k` of the contour walk to butterfly edge
types, together with concrete figure witnesses, proved under standard Lean axioms.

## Main declarations

- **Top-down subtree rotation**: `rotateButterfly`, `unrotateButterfly`, `rotateTree`,
  `unrotateTree`, `rotateTreeEquiv`, `downCountModFrom_contourWalkButterfly`,
  `downCountMod_contourWalkTree`, `rotatedWalkEquiv`, `numDown_rotatedWalkEquiv`,
  `downCountMod_rotatedWalkEquiv`, and `card_boundedKDyckPath_zero_eq_card_tree`.
- **Concrete witnesses**: `fig3Tree`, `figBrownPath`, `contourWalkTree_fig3Tree`,
  `figBrownPath_downCountMod`, `rotateTree_fig3Tree_edgeCount`, `figThreeDyckPath`, and
  `figThreeDyckPath_downCountMod`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Section 2 (Figure 3
  `\label{brown}` at lines 259–323 and Figure 4 at lines 328–400) and Section 3 (Figure 6
  `\label{threeDyck}` at lines 455–488 and top-down rotation at lines 513–571).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13937

private lemma height_flatMap_eq_zero {k : ℕ} {α : Type*} (l : List α) (f : α → List KDyckStep)
    (hf : ∀ x ∈ l, kDyckHeight k (f x) = 0) : kDyckHeight k (l.flatMap f) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, kDyckHeight_append, hf a List.mem_cons_self, zero_add]
    exact ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)

/-! ### 4. Top-Down Subtree Rotation and Down-Step Residue Matching -/

mutual

/-- Top-down subtree rotation on a `k`-butterfly with shift parameter `s : Fin k`: cyclically
shifts the `k` child lists so slot `j` receives `children (j - (s + 1))`, then recursively
rotates children in slot `j` with shift `j`. -/
@[expose] def rotateButterfly {k : ℕ} [NeZero k] (s : Fin k) : KButterfly k → KButterfly k
  | .node children =>
    .node fun j ↦ rotateButterflyList j (children (j - (s + 1)))

/-- Auxiliary map of `rotateButterfly` over a list of `k`-butterflies. -/
@[expose] def rotateButterflyList {k : ℕ} [NeZero k] (s : Fin k) :
    List (KButterfly k) → List (KButterfly k)
  | [] => []
  | b :: bs => rotateButterfly s b :: rotateButterflyList s bs

end

private lemma rotateButterflyList_eq_map {k : ℕ} [NeZero k] (s : Fin k)
    (bs : List (KButterfly k)) :
    rotateButterflyList s bs = bs.map (rotateButterfly s) := by
  induction bs with | nil => rfl | cons b bs ih => simp [rotateButterflyList, ih]

/-- Unfolding of `rotateButterfly` on a node. -/
@[simp] theorem rotateButterfly_node {k : ℕ} [NeZero k] (s : Fin k)
    (children : Fin k → List (KButterfly k)) :
    rotateButterfly s (.node children) =
      .node fun j ↦ (children (j - (s + 1))).map (rotateButterfly j) := by
  simp only [rotateButterfly, rotateButterflyList_eq_map]

mutual

/-- Inverse top-down subtree rotation on a `k`-butterfly with shift parameter `s : Fin k`. -/
@[expose] def unrotateButterfly {k : ℕ} [NeZero k] (s : Fin k) : KButterfly k → KButterfly k
  | .node children =>
    .node fun i ↦ unrotateButterflyList (s + 1 + i) (children (s + 1 + i))

/-- Auxiliary map of `unrotateButterfly` over a list of `k`-butterflies. -/
@[expose] def unrotateButterflyList {k : ℕ} [NeZero k] (s : Fin k) :
    List (KButterfly k) → List (KButterfly k)
  | [] => []
  | b :: bs => unrotateButterfly s b :: unrotateButterflyList s bs

end

private lemma unrotateButterflyList_eq_map {k : ℕ} [NeZero k] (s : Fin k)
    (bs : List (KButterfly k)) :
    unrotateButterflyList s bs = bs.map (unrotateButterfly s) := by
  induction bs with | nil => rfl | cons b bs ih => simp [unrotateButterflyList, ih]

/-- Unfolding of `unrotateButterfly` on a node. -/
@[simp] theorem unrotateButterfly_node {k : ℕ} [NeZero k] (s : Fin k)
    (children : Fin k → List (KButterfly k)) :
    unrotateButterfly s (.node children) =
      .node fun i ↦ (children (s + 1 + i)).map (unrotateButterfly (s + 1 + i)) := by
  simp only [unrotateButterfly, unrotateButterflyList_eq_map]

private lemma unrotateButterfly_rotateButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    ∀ s : Fin k, unrotateButterfly s (rotateButterfly s b) = b := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      intro s
      simp only [rotateButterfly_node, unrotateButterfly_node, List.map_map, Function.comp_def]
      congr 1; funext i
      rw [add_sub_cancel_left (s + 1) i]
      have hmap_id : ∀ (l : List (KButterfly k)),
          (∀ c ∈ l, unrotateButterfly (s + 1 + i) (rotateButterfly (s + 1 + i) c) = c) →
          l.map (fun c ↦ unrotateButterfly (s + 1 + i) (rotateButterfly (s + 1 + i) c)) = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons c cs hcs =>
          simp only [List.map_cons, hl c List.mem_cons_self,
            hcs fun d hd ↦ hl d (List.mem_cons_of_mem c hd)]
      exact hmap_id (children i) fun c hc ↦
        ih c.numNodes (hn ▸ KButterfly.numNodes_child_lt children hc) c rfl (s + 1 + i)

private lemma rotateButterfly_unrotateButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    ∀ s : Fin k, rotateButterfly s (unrotateButterfly s b) = b := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      intro s
      simp only [unrotateButterfly_node, rotateButterfly_node, List.map_map, Function.comp_def]
      congr 1; funext j
      rw [add_sub_cancel (s + 1) j]
      have hmap_id : ∀ (l : List (KButterfly k)),
          (∀ c ∈ l, rotateButterfly j (unrotateButterfly j c) = c) →
          l.map (fun c ↦ rotateButterfly j (unrotateButterfly j c)) = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons c cs hcs =>
          simp only [List.map_cons, hl c List.mem_cons_self,
            hcs fun d hd ↦ hl d (List.mem_cons_of_mem c hd)]
      exact hmap_id (children j) fun c hc ↦
        ih c.numNodes (hn ▸ KButterfly.numNodes_child_lt children hc) c rfl j

private lemma numNodes_rotateButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    ∀ s : Fin k, (rotateButterfly s b).numNodes = b.numNodes := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      intro s
      rw [← hn]
      simp only [rotateButterfly_node, KButterfly.numNodes_node, List.map_map, Function.comp_def]
      congr 1
      have hmap : ∀ j : Fin k,
          ((children (j - (s + 1))).map fun c ↦ (rotateButterfly j c).numNodes).sum =
          ((children (j - (s + 1))).map KButterfly.numNodes).sum := fun j ↦
        congrArg List.sum (List.map_congr_left fun c hc ↦
          ih c.numNodes (hn ▸ KButterfly.numNodes_child_lt children hc) c rfl j)
      simp_rw [hmap]
      exact Equiv.sum_comp (Equiv.subRight (s + 1))
        (fun i : Fin k ↦ ((children i).map KButterfly.numNodes).sum)

/-- Top-down subtree rotation on a `k`-non-crossing tree `t`, applying `rotateButterfly ⟨k - 1, _⟩`
to each root child butterfly. -/
@[expose] def rotateTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) : KNoncrossingTree k where
  rootChildren := t.rootChildren.map (rotateButterfly ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩)

/-- Definitional unfolding of `rotateTree`. -/
theorem rotateTree_def {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    rotateTree t =
      ⟨t.rootChildren.map (rotateButterfly ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩)⟩ := rfl

/-- Inverse top-down subtree rotation on a `k`-non-crossing tree `t`. -/
@[expose] def unrotateTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) : KNoncrossingTree k where
  rootChildren := t.rootChildren.map (unrotateButterfly ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩)

/-- Definitional unfolding of `unrotateTree`. -/
theorem unrotateTree_def {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    unrotateTree t =
      ⟨t.rootChildren.map (unrotateButterfly ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩)⟩ := rfl

/-- Top-down subtree rotation packaged as a self-equivalence on `KNoncrossingTree k`. -/
@[expose] def rotateTreeEquiv (k : ℕ) [NeZero k] : KNoncrossingTree k ≃ KNoncrossingTree k where
  toFun := rotateTree
  invFun := unrotateTree
  left_inv t := by
    cases t with
    | mk bs =>
      ext1
      simp only [rotateTree, unrotateTree, List.map_map, Function.comp_def,
        unrotateButterfly_rotateButterfly, List.map_id']
  right_inv t := by
    cases t with
    | mk bs =>
      ext1
      simp only [rotateTree, unrotateTree, List.map_map, Function.comp_def,
        rotateButterfly_unrotateButterfly, List.map_id']

/-- Application of `rotateTreeEquiv k` equals `rotateTree`. -/
@[simp] theorem rotateTreeEquiv_apply {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    rotateTreeEquiv k t = rotateTree t := rfl

/-- Application of `(rotateTreeEquiv k).symm` equals `unrotateTree`. -/
@[simp] theorem rotateTreeEquiv_symm_apply {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (rotateTreeEquiv k).symm t = unrotateTree t := rfl

/-- `rotateTree` preserves the total number of nodes. -/
@[simp] theorem numNodes_rotateTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (rotateTree t).numNodes = t.numNodes := by
  simp only [KNoncrossingTree.numNodes_def, rotateTree, List.map_map, Function.comp_def]
  congr 2; exact List.map_congr_left fun b _ ↦ numNodes_rotateButterfly b _

/-- `rotateTree` preserves the total number of edges. -/
@[simp] theorem numEdges_rotateTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (rotateTree t).numEdges = t.numEdges := by
  have h1 := (rotateTree t).numEdges_add_one
  have h2 := t.numEdges_add_one
  have h3 := numNodes_rotateTree t; omega

private lemma downCountModFrom_flatMap_zero {k : ℕ} [NeZero k] (h : ℤ)
    (l : List (KButterfly k)) (r : Fin k) :
    downCountModFrom k h (l.flatMap contourWalkButterfly) r =
      (l.map fun c ↦ downCountModFrom k h (contourWalkButterfly c) r).sum := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, downCountModFrom_append, kDyckHeight_contourWalkButterfly, add_zero,
      List.map_cons, List.sum_cons, ih]

private lemma downCountModFrom_inner_pos {k : ℕ} [NeZero k]
    (children : Fin k → List (KButterfly k)) (r : Fin k) :
    ∀ (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s + n ≤ k) (h0 : ℤ),
      downCountModFrom k h0
        (((List.finRange n).map fun j : Fin n ↦ (⟨s + j.1, by omega⟩ : Fin k)).flatMap
          fun i ↦ (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly)
        r =
      ∑ j : Fin n,
        downCountModFrom k (h0 + (j.1 + 1 : ℕ))
          ((children ⟨s + j.1, by omega⟩).flatMap contourWalkButterfly) r
  | 0, _, _, _, _ => by simp
  | n + 1, s, hs1, hsn, h0 => by
    rw [List.finRange_succ, List.map_cons, List.flatMap_cons, downCountModFrom_append,
      Fin.sum_univ_succ]
    have hs0 : s + (0 : Fin (n + 1)).1 ≠ 0 := by simp; omega
    simp only [hs0, ↓reduceIte, downCountModFrom_append, downCountModFrom_cons_U,
      downCountModFrom_nil, zero_add]
    have hpart0 : kDyckHeight k
        ((children ⟨s + (0 : Fin (n + 1)).1, by omega⟩).flatMap contourWalkButterfly) = 0 :=
      height_flatMap_eq_zero _ contourWalkButterfly fun c _ ↦ kDyckHeight_contourWalkButterfly c
    have hh : kDyckHeight k ([KDyckStep.U] ++
        (children ⟨s + (0 : Fin (n + 1)).1, by omega⟩).flatMap contourWalkButterfly) = 1 := by
      rw [kDyckHeight_append, hpart0]; simp
    rw [hh, List.map_map]
    have hih := downCountModFrom_inner_pos children r n (s + 1) (by omega) (by omega) (h0 + 1)
    have hmap_eq : ((List.finRange n).map
          ((fun j : Fin (n + 1) ↦ (⟨s + j.1, by omega⟩ : Fin k)) ∘ Fin.succ)) =
        (List.finRange n).map fun j : Fin n ↦ (⟨s + 1 + j.1, by omega⟩ : Fin k) := by
      refine List.map_congr_left fun j _ ↦ ?_
      ext; simp; omega
    rw [hmap_eq, hih]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (⟨s + (Fin.succ j).1, by omega⟩ : Fin k) = ⟨s + 1 + j.1, by omega⟩ := by
      ext; simp; omega
    rw [hidx]
    congr 1; simp only [Fin.val_succ]; push_cast; ring

private lemma downCountModFrom_inner_finRange {k : ℕ} [NeZero k] (h : ℤ)
    (children : Fin k → List (KButterfly k)) (r : Fin k) :
    downCountModFrom k (h + 1)
      ((List.finRange k).flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly) r =
    ∑ i : Fin k,
      downCountModFrom k (h + (i.1 + 1 : ℕ)) ((children i).flatMap contourWalkButterfly) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [List.finRange_succ, List.flatMap_cons, downCountModFrom_append, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, List.nil_append, zero_add]
  have hpart0 : kDyckHeight (m + 1) ((children 0).flatMap contourWalkButterfly) = 0 :=
    height_flatMap_eq_zero _ contourWalkButterfly fun c _ ↦ kDyckHeight_contourWalkButterfly c
  rw [hpart0, add_zero]
  congr 1
  have hmap_eq : ((List.finRange m).map Fin.succ) =
      (List.finRange m).map fun j : Fin m ↦ (⟨1 + j.1, by omega⟩ : Fin (m + 1)) := by
    refine List.map_congr_left fun j _ ↦ ?_
    ext; simp; omega
  rw [hmap_eq, downCountModFrom_inner_pos children r m 1 le_rfl (by omega) (h + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : Fin.succ j = (⟨1 + j.1, by omega⟩ : Fin (m + 1)) := by ext; simp; omega
  rw [hidx]
  congr 1; push_cast; ring

private lemma kDyckResidue_add_one_add_fin_eq {k : ℕ} [NeZero k] (h : ℤ) (i : Fin k) :
    kDyckResidue k (h + (i.1 + 1 : ℕ)) = kDyckResidue k h + 1 + i := by
  rw [kDyckResidue_add_one_add_fin]
  congr 1
  ext
  have hkpos : 0 < k := NeZero.pos k
  have hk : (0 : ℤ) < k := Int.natCast_pos.mpr hkpos
  have h0 : 0 ≤ (h - 1) % (k : ℤ) := Int.emod_nonneg _ hk.ne'
  have h0' : 0 ≤ h % (k : ℤ) := Int.emod_nonneg _ hk.ne'
  have hval : (kDyckResidue k h).1 = ((h - 1) % (k : ℤ)).toNat := rfl
  simp only [Fin.val_add, Fin.val_one', hval]
  have h1 : (h - 1 + (1 : ℤ)) % (k : ℤ) = h % (k : ℤ) := by ring_nf
  have hcast : (((((h - 1) % (k : ℤ)).toNat + 1 % k) % k : ℕ) : ℤ) = (h % (k : ℤ)) := by
    rw [Int.natCast_emod, Nat.cast_add, Int.natCast_emod,
      show (((h - 1) % (k : ℤ)).toNat : ℤ) = (h - 1) % (k : ℤ) from Int.toNat_of_nonneg h0,
      Int.emod_add_emod, add_comm, Int.emod_add_emod, add_comm]
    exact h1
  exact Int.ofNat.inj ((Int.toNat_of_nonneg h0').trans hcast.symm)

/-- On a `k`-butterfly `b`, the down-steps of `contourWalkButterfly b` starting from height `h`
that land in residue class `r : Fin k` count the type-`r` edges of
`rotateButterfly (kDyckResidue k h) b` plus `1` if `kDyckResidue k h = r`
(for the trailing return down-step). -/
theorem downCountModFrom_contourWalkButterfly {k : ℕ} [NeZero k] (h : ℤ) (b : KButterfly k)
    (r : Fin k) :
    downCountModFrom k h (contourWalkButterfly b) r =
      (rotateButterfly (kDyckResidue k h) b).edgeCountOfType r +
        (if kDyckResidue k h = r then 1 else 0) := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b h with
  | ind n ih =>
    cases b with
    | node children =>
      have h0_node := kDyckHeight_contourWalkButterfly (.node children)
      rw [contourWalkButterfly_node] at h0_node ⊢
      rw [downCountModFrom_append, downCountModFrom_append,
        downCountModFrom_cons_U, downCountModFrom_nil, zero_add]
      set inner := (List.finRange k).flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly
      have hend_h : h + kDyckHeight k ([KDyckStep.U] ++ inner) = h + k := by
        rw [kDyckHeight_append] at h0_node
        simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_D, add_zero] at h0_node
        omega
      rw [hend_h, downCountModFrom_cons_D, downCountModFrom_nil, add_zero, kDyckResidue_add_k]
      have hinner_eq : downCountModFrom k (h + kDyckHeight k [KDyckStep.U]) inner r =
          downCountModFrom k (h + 1) inner r := by simp
      rw [hinner_eq, downCountModFrom_inner_finRange, rotateButterfly_node,
        KButterfly.edgeCountOfType_node]
      have hterm : ∀ i : Fin k,
          downCountModFrom k (h + (i.1 + 1 : ℕ)) ((children i).flatMap contourWalkButterfly) r =
            (if kDyckResidue k h + 1 + i = r then (children i).length else 0) +
              ((children i).map fun c ↦
                (rotateButterfly (kDyckResidue k h + 1 + i) c).edgeCountOfType r).sum := by
        intro i
        rw [downCountModFrom_flatMap_zero]
        have hmap : (children i).map (fun c ↦
            downCountModFrom k (h + (i.1 + 1 : ℕ)) (contourWalkButterfly c) r) =
            (children i).map (fun c ↦
              (rotateButterfly (kDyckResidue k h + 1 + i) c).edgeCountOfType r +
                (if kDyckResidue k h + 1 + i = r then 1 else 0)) := by
          refine List.map_congr_left fun c hc ↦ ?_
          rw [ih c.numNodes (hn ▸ KButterfly.numNodes_child_lt children hc)
            (h + (i.1 + 1 : ℕ)) c rfl, kDyckResidue_add_one_add_fin_eq]
        rw [hmap]
        induction (children i) with
        | nil => simp
        | cons c cs hcs =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, hcs]; split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have hlen_sum :
          (∑ i : Fin k, if kDyckResidue k h + 1 + i = r then (children i).length else 0) =
            (children (r - (kDyckResidue k h + 1))).length := by
        rw [Finset.sum_eq_single (r - (kDyckResidue k h + 1))]
        · simp [add_sub_cancel]
        · intro i _ hi
          have hne : kDyckResidue k h + 1 + i ≠ r := fun h ↦ hi (eq_sub_of_add_eq' h)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hrec_sum :
          (∑ i : Fin k, ((children i).map fun c ↦
            (rotateButterfly (kDyckResidue k h + 1 + i) c).edgeCountOfType r).sum) =
          (∑ j : Fin k, (((children (j - (kDyckResidue k h + 1))).map (rotateButterfly j)).map
            fun c ↦ c.edgeCountOfType r).sum) := by
        simp_rw [List.map_map, Function.comp_def]
        refine Fintype.sum_bijective (fun i : Fin k ↦ kDyckResidue k h + 1 + i)
          (Equiv.addLeft (kDyckResidue k h + 1)).bijective _ _ fun i ↦ ?_
        simp [add_sub_cancel_left]
      rw [hlen_sum, hrec_sum, List.length_map]

/-- The down-step landing residue counts of `contourWalkTree t` match the edge-type counts of
`rotateTree t`. -/
theorem downCountMod_contourWalkTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) (r : Fin k) :
    (contourWalkTree t).downCountMod r = (rotateTree t).edgeCountOfType r := by
  rw [BoundedKDyckPath.downCountMod_def, toList_contourWalkTree, downCountModFrom_flatMap_zero,
    KNoncrossingTree.edgeCountOfType_def, KNoncrossingTree.edgeCountOfTypeAt_def, rotateTree,
    List.length_map, List.map_map, Function.comp_def]
  have hmap : t.rootChildren.map (fun b ↦ downCountModFrom k 0 (contourWalkButterfly b) r) =
      t.rootChildren.map (fun b ↦
        (rotateButterfly ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ b).edgeCountOfType r +
          (if (⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ : Fin k) = r then 1 else 0)) :=
    List.map_congr_left fun b _ ↦ by rw [downCountModFrom_contourWalkButterfly, kDyckResidue_zero]
  rw [hmap]
  induction t.rootChildren with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    by_cases hr : r = ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩
    · subst hr; simp; omega
    · have hr' : (⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ : Fin k) ≠ r := Ne.symm hr
      simp [hr, hr']

/-- Statistic-preserving bijection `KNoncrossingTree k ≃ BoundedKDyckPath k 0` obtained by
composing inverse top-down subtree rotation with the contour walk. -/
def rotatedWalkEquiv (k : ℕ) [NeZero k] : KNoncrossingTree k ≃ BoundedKDyckPath k 0 :=
  (rotateTreeEquiv k).symm.trans (contourWalkEquiv k)

/-- Application of `rotatedWalkEquiv k` equals `contourWalkTree (unrotateTree t)`. -/
@[simp] theorem rotatedWalkEquiv_apply {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    rotatedWalkEquiv k t = contourWalkTree (unrotateTree t) := by
  simp [rotatedWalkEquiv]

/-- `rotatedWalkEquiv k` sends `t.numEdges` to the number of down-steps. -/
theorem numDown_rotatedWalkEquiv {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (rotatedWalkEquiv k t).numDown = t.numEdges := by
  rw [rotatedWalkEquiv_apply, numDown_contourWalkTree]
  have h1 := (unrotateTree t).numEdges_add_one; have h2 := t.numEdges_add_one
  have h3 := numNodes_rotateTree (unrotateTree t)
  rw [show rotateTree (unrotateTree t) = t from (rotateTreeEquiv k).apply_symm_apply t] at h3
  omega

/-- `rotatedWalkEquiv k` maps edge type counts `t.edgeCountOfType r` bijectively to down-step
landing residue counts `downCountMod r`. -/
theorem downCountMod_rotatedWalkEquiv {k : ℕ} [NeZero k] (t : KNoncrossingTree k)
    (r : Fin k) :
    (rotatedWalkEquiv k t).downCountMod r = t.edgeCountOfType r := by
  rw [rotatedWalkEquiv_apply, downCountMod_contourWalkTree,
    show rotateTree (unrotateTree t) = t from (rotateTreeEquiv k).apply_symm_apply t]

/-- Classical finite type instance on `0`-bounded `k`-Dyck paths with `N` down-steps and prescribed
down-step residue vector `a : Fin k → ℕ`. -/
noncomputable instance instFintypeBoundedKDyckPathStat (k : ℕ) [NeZero k] (N : ℕ) (a : Fin k → ℕ) :
    Fintype { p : BoundedKDyckPath k 0 // p.numDown = N ∧ p.downCountMod = a } := by
  classical
  exact Fintype.ofInjective
    (fun x : { p : BoundedKDyckPath k 0 // p.numDown = N ∧ p.downCountMod = a } ↦
      (⟨x.1, x.2.1⟩ : { p : BoundedKDyckPath k 0 // p.numDown = N }))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Classical finite type instance on `k`-non-crossing trees with `N + 1` nodes and prescribed
edge-type count vector `a : Fin k → ℕ`. -/
noncomputable instance instFintypeKNoncrossingTreeStat (k : ℕ) [NeZero k] (N : ℕ) (a : Fin k → ℕ) :
    Fintype { t : KNoncrossingTree k // t.numNodes = N + 1 ∧ t.edgeCountOfType = a } := by
  classical
  exact Fintype.ofInjective
    (fun x : { t : KNoncrossingTree k // t.numNodes = N + 1 ∧ t.edgeCountOfType = a } ↦
      (⟨x.1, x.2.1⟩ : { t : KNoncrossingTree k // t.numNodes = N + 1 }))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Equinumerosity of `0`-bounded `k`-Dyck paths with `N` down-steps and down-step residue vector
`a` and `k`-non-crossing trees with `N + 1` nodes and edge-type vector `a`. -/
theorem card_boundedKDyckPath_zero_eq_card_tree (k : ℕ) [NeZero k] (N : ℕ) (a : Fin k → ℕ) :
    Fintype.card { p : BoundedKDyckPath k 0 // p.numDown = N ∧ p.downCountMod = a } =
      Fintype.card { t : KNoncrossingTree k // t.numNodes = N + 1 ∧ t.edgeCountOfType = a } := by
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨(rotatedWalkEquiv k).symm x.1, by
        have hp := (rotatedWalkEquiv k).apply_symm_apply x.1
        have hdown := numDown_rotatedWalkEquiv ((rotatedWalkEquiv k).symm x.1)
        rw [hp, x.2.1] at hdown
        have hnodes := ((rotatedWalkEquiv k).symm x.1).numEdges_add_one
        refine ⟨by omega, ?_⟩
        ext r; have hmod := downCountMod_rotatedWalkEquiv ((rotatedWalkEquiv k).symm x.1) r
        rw [hp] at hmod; rw [← hmod, x.2.2]⟩
      invFun := fun y ↦ ⟨rotatedWalkEquiv k y.1, by
        have hnodes := y.1.numEdges_add_one; have hdown := numDown_rotatedWalkEquiv y.1
        refine ⟨by omega, ?_⟩
        ext r; rw [downCountMod_rotatedWalkEquiv, y.2.2]⟩
      left_inv := fun x ↦ Subtype.ext ((rotatedWalkEquiv k).apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((rotatedWalkEquiv k).symm_apply_apply y.1) }

/-! ### 5. Concrete Witnesses from Figures 3, 4, and 6 -/

private def allPrefixesNonnegFrom (k : ℕ) : ℤ → List KDyckStep → Bool
  | _, [] => true
  | h, .U :: l => allPrefixesNonnegFrom k (h + 1) l
  | h, .D :: l => decide (0 ≤ h - (k : ℤ)) && allPrefixesNonnegFrom k (h - (k : ℤ)) l

private lemma allPrefixesNonnegFrom_spec (k : ℕ) (h : ℤ) (hh : 0 ≤ h) (l : List KDyckStep)
    (hall : allPrefixesNonnegFrom k h l = true) (i : ℕ) :
    0 ≤ h + kDyckHeight k (l.take i) := by
  induction l generalizing h i with
  | nil => simp only [List.take_nil, kDyckHeight_nil, add_zero]; exact hh
  | cons s l ih =>
    cases i with
    | zero => simp only [List.take_zero, kDyckHeight_nil, add_zero]; exact hh
    | succ i =>
      cases s with
      | U =>
        simp only [allPrefixesNonnegFrom, List.take_succ_cons, kDyckHeight_cons, KDyckStep.delta_U]
          at hall ⊢
        have := ih (h + 1) (by omega) hall i; omega
      | D =>
        simp only [allPrefixesNonnegFrom, Bool.and_eq_true, decide_eq_true_eq, List.take_succ_cons,
          kDyckHeight_cons, KDyckStep.delta_D] at hall ⊢
        have := ih (h - (k : ℤ)) hall.1 hall.2 i; omega

/-- A leaf `k`-butterfly with no children in any slot. -/
@[expose] def leafButterfly (k : ℕ) : KButterfly k := .node fun _ ↦ []

/-- Concrete `10`-node `2`-non-crossing tree whose contour walk has `2` odd-landing and `7`
even-landing down-steps. -/
@[expose] def fig3Tree : KNoncrossingTree 2 where
  rootChildren :=
    [ .node fun i ↦ match i with
        | ⟨0, _⟩ =>
          [ .node fun j ↦ match j with
              | ⟨0, _⟩ => [leafButterfly 2]
              | ⟨1, _⟩ =>
                [ .node fun r ↦ match r with
                    | ⟨0, _⟩ => [leafButterfly 2, leafButterfly 2]
                    | ⟨1, _⟩ => [] ] ]
        | ⟨1, _⟩ => [leafButterfly 2]
    , .node fun i ↦ match i with | ⟨0, _⟩ => [] | ⟨1, _⟩ => [leafButterfly 2] ]

/-- Step sequence of the concrete `27`-step non-negative `2`-Dyck path associated with
`fig3Tree`. -/
@[expose] def figBrownList : List KDyckStep :=
  [ .U, .U, .U, .U, .D, .U, .U, .U, .U, .D, .U, .U, .D, .U, .D, .D,
    .U, .U, .U, .D, .D, .U, .U, .U, .U, .D, .D ]

/-- Concrete `27`-step `0`-bounded `2`-Dyck path with `9` down-steps (`2` landing at odd height and
`7` landing at even height). -/
@[expose] def figBrownPath : BoundedKDyckPath 2 0 where
  toList := figBrownList
  count_U_eq := by decide
  prefix_ge i := by
    rw [Nat.cast_zero, neg_zero]
    have := allPrefixesNonnegFrom_spec 2 0 le_rfl figBrownList (by decide) i; omega

/-- The contour walk of `fig3Tree` is `figBrownPath`. -/
theorem contourWalkTree_fig3Tree : contourWalkTree fig3Tree = figBrownPath := by
  ext1; simp only [toList_contourWalkTree]; decide

/-- In `figBrownPath`, `2` down-steps land at odd height (residue index `0`) and `7` land at even
height (residue index `1`). -/
theorem figBrownPath_downCountMod :
    figBrownPath.downCountMod 0 = 2 ∧ figBrownPath.downCountMod 1 = 7 := by decide

/-- After top-down subtree rotation, `rotateTree fig3Tree` has `2` left edges (type `0`) and `7`
right edges (type `1`). -/
theorem rotateTree_fig3Tree_edgeCount :
    (rotateTree fig3Tree).edgeCountOfType 0 = 2 ∧
      (rotateTree fig3Tree).edgeCountOfType 1 = 7 := by decide

/-- Step sequence of a concrete `40`-step non-negative `3`-Dyck path with `10` down-steps. -/
@[expose] def figThreeDyckList : List KDyckStep :=
  [ .U, .U, .U, .U, .U, .U, .D, .U, .U, .U, .U, .U, .D, .D, .U, .D, .U, .U, .U, .U,
    .U, .D, .U, .U, .U, .U, .D, .U, .D, .U, .U, .U, .U, .U, .U, .U, .U, .D, .D, .D ]

/-- Concrete `40`-step `0`-bounded `3`-Dyck path with `10` down-steps (`6`, `1`, and `3` landing at
levels `0`, `1`, and `2` modulo `3`). -/
@[expose] def figThreeDyckPath : BoundedKDyckPath 3 0 where
  toList := figThreeDyckList
  count_U_eq := by decide
  prefix_ge i := by
    rw [Nat.cast_zero, neg_zero]
    have := allPrefixesNonnegFrom_spec 3 0 le_rfl figThreeDyckList (by decide) i; omega

/-- In `figThreeDyckPath`, `6` down-steps land on level `0 (mod 3)` (residue `2`), `1` lands on
level `1 (mod 3)` (residue `0`), and `3` land on level `2 (mod 3)` (residue `1`). -/
theorem figThreeDyckPath_downCountMod :
    figThreeDyckPath.downCountMod 2 = 6 ∧
      figThreeDyckPath.downCountMod 0 = 1 ∧
      figThreeDyckPath.downCountMod 1 = 3 := by decide

end Papers.arxiv_2403_13937
