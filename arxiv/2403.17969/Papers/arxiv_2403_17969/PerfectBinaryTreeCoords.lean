module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Papers.arxiv_2403_17969.Defs

import Mathlib.Tactic.Ring

/-!
# Perfect Binary Tree Coordinates, Edge Ordering, and Equations (1)–(6)

Formalizes the level-and-horizontal coordinate system, child operations, Equations (1)–(2),
bottom-to-top left-to-right edge ordering, consecutive prime edge labeling, and Equations (3)–(6)
on `SimpleGraph.perfectBinaryTree l` for `arXiv:2403.17969v1` (§5.2).

## Main declarations

- Coordinates & navigation: `horizIdx`, `ext_depth_horizIdx`, `leftChild`, `rightChild`,
  `adj_iff_of_depth_lt`, `isLeaf_of_depth_eq`, `inducedWeight_perfectBinaryTree_root`,
  `inducedWeight_perfectBinaryTree_leaf`, `inducedWeight_perfectBinaryTree_internal`
- Equations (1)–(2): `pbtVertexEquiv`, `eq1_vertex_count`, `eq1_sum_pow_two`, `pbt_card_ne_two_pow`,
  `pbt_leaf_count`, `pbtEdgeEquivRootSub`, `eq2_edge_count`
- Edge ordering & Equations (3)–(6): `pbtEdgeIdx`, `pbtEdgeFinEquiv`, `pbtPrimeLabeling`,
  `isConsecutivePrimeEdgeLabeling_pbtPrimeLabeling`, `inducedWeight_pbtPrimeLabeling_root`,
  `inducedWeight_pbtPrimeLabeling_leaf`, `inducedWeight_pbtPrimeLabeling_internal`,
  `inducedWeight_pbtPrimeLabeling_secondToLast`, `inducedWeight_pbtPrimeLabeling_internalLevel`

## Source correspondence & errata

- `template.tex:241, 246` (Eqs. 1–2); `template.tex:286, 292, 306, 332` ($v_l = 2^l$ counts
  leaves `pbt_leaf_count`, not total vertices `pbt_card_ne_two_pow`); `template.tex:254–275`
  (Eqs. 3–6; Eq. 6 prints `k < 1` at `template.tex:267` for $2 \le k \le l - 1$).
-/

public section

namespace Papers.arxiv_2403_17969

open SimpleGraph

/-! ### 1. Horizontal Coordinates and Child Navigation -/

section Coords

/-- Zero-indexed left-to-right position of a vertex within its depth level in
`SimpleGraph.PerfectBinaryTreeVertex h`. -/
def horizIdx : {h : ℕ} → PerfectBinaryTreeVertex h → ℕ
  | _, .root => 0
  | _, .left u => horizIdx u
  | _, .right u => 2 ^ u.depth + horizIdx u

@[simp] theorem horizIdx_root {h : ℕ} :
    horizIdx (.root : PerfectBinaryTreeVertex h) = 0 := by simp only [horizIdx]

@[simp] theorem horizIdx_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    horizIdx (PerfectBinaryTreeVertex.left u) = horizIdx u := by simp only [horizIdx]

@[simp] theorem horizIdx_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    horizIdx (PerfectBinaryTreeVertex.right u) = 2 ^ u.depth + horizIdx u := by
  simp only [horizIdx]

/-- Every vertex `v` satisfies `horizIdx v < 2 ^ v.depth`. -/
theorem horizIdx_lt {h : ℕ} (v : PerfectBinaryTreeVertex h) : horizIdx v < 2 ^ v.depth := by
  induction h with
  | zero => cases v; simp
  | succ h ih =>
    cases v with
    | root => simp
    | left u =>
      rw [horizIdx_left, PerfectBinaryTreeVertex.depth_left]
      exact lt_of_lt_of_le (ih u) (Nat.pow_le_pow_right (by omega) (Nat.le_succ u.depth))
    | right u =>
      have := ih u; rw [horizIdx_right, PerfectBinaryTreeVertex.depth_right, pow_succ']; omega

/-- Moving to the parent halves `horizIdx`. -/
theorem horizIdx_parent_of_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v ≠ .root) :
    horizIdx v.parent = horizIdx v / 2 := by
  induction h with
  | zero => cases v; exact (hv rfl).elim
  | succ h ih =>
    cases v with
    | root => exact (hv rfl).elim
    | left u =>
      by_cases hu : u = .root
      · subst hu; simp
      · rw [PerfectBinaryTreeVertex.parent_left_of_ne_root hu, horizIdx_left, horizIdx_left,
          ih hu]
    | right u =>
      by_cases hu : u = .root
      · subst hu; simp
      · have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hu
        have hpos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hu
        have hpow : 2 ^ u.depth = 2 * 2 ^ (u.depth - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [PerfectBinaryTreeVertex.parent_right_of_ne_root hu, horizIdx_right, horizIdx_right,
          ih hu, hdp, hpow, Nat.mul_add_div (by omega)]

/-- A vertex in `PerfectBinaryTreeVertex h` is uniquely determined by `(v.depth, horizIdx v)`. -/
theorem ext_depth_horizIdx {h : ℕ} {u v : PerfectBinaryTreeVertex h}
    (hd : u.depth = v.depth) (hx : horizIdx u = horizIdx v) : u = v := by
  induction h with
  | zero => cases u; cases v; rfl
  | succ h ih =>
    match u, v with
    | .root, .root => rfl
    | .root, .left _ | .root, .right _ | .left _, .root | .right _, .root =>
      simp only [PerfectBinaryTreeVertex.depth_root, PerfectBinaryTreeVertex.depth_left,
        PerfectBinaryTreeVertex.depth_right] at hd; omega
    | .left u', .left v' =>
      simp only [PerfectBinaryTreeVertex.depth_left, Nat.add_right_cancel_iff] at hd
      exact congrArg _ (ih hd (by simpa [horizIdx_left] using hx))
    | .left u', .right v' =>
      simp only [PerfectBinaryTreeVertex.depth_left, PerfectBinaryTreeVertex.depth_right,
        Nat.add_right_cancel_iff] at hd
      have := horizIdx_lt u'; rw [horizIdx_left, horizIdx_right, ← hd] at hx; omega
    | .right u', .left v' =>
      simp only [PerfectBinaryTreeVertex.depth_left, PerfectBinaryTreeVertex.depth_right,
        Nat.add_right_cancel_iff] at hd
      have := horizIdx_lt v'; rw [horizIdx_right, horizIdx_left, hd] at hx; omega
    | .right u', .right v' =>
      simp only [PerfectBinaryTreeVertex.depth_right, Nat.add_right_cancel_iff] at hd
      rw [horizIdx_right, horizIdx_right, hd] at hx
      exact congrArg _ (ih hd (by omega))

/-- Left child of a vertex `v` with `v.depth < h` in `PerfectBinaryTreeVertex h`. -/
def leftChild : {h : ℕ} → (v : PerfectBinaryTreeVertex h) → v.depth < h →
    PerfectBinaryTreeVertex h
  | 0, v, hv => False.elim (by cases v; simp at hv)
  | _ + 1, .root, _ => .left .root
  | _ + 1, .left u, hv => .left (leftChild u (Nat.succ_lt_succ_iff.mp hv))
  | _ + 1, .right u, hv => .right (leftChild u (Nat.succ_lt_succ_iff.mp hv))

/-- Right child of a vertex `v` with `v.depth < h` in `PerfectBinaryTreeVertex h`. -/
def rightChild : {h : ℕ} → (v : PerfectBinaryTreeVertex h) → v.depth < h →
    PerfectBinaryTreeVertex h
  | 0, v, hv => False.elim (by cases v; simp at hv)
  | _ + 1, .root, _ => .right .root
  | _ + 1, .left u, hv => .left (rightChild u (Nat.succ_lt_succ_iff.mp hv))
  | _ + 1, .right u, hv => .right (rightChild u (Nat.succ_lt_succ_iff.mp hv))

@[simp] theorem leftChild_root {h : ℕ}
    (hv : (.root : PerfectBinaryTreeVertex (h + 1)).depth < h + 1) :
    leftChild .root hv = .left .root := by simp only [leftChild]
@[simp] theorem leftChild_left {h : ℕ} (u : PerfectBinaryTreeVertex h)
    (hv : (PerfectBinaryTreeVertex.left u).depth < h + 1) :
    leftChild (.left u) hv = .left (leftChild u (Nat.succ_lt_succ_iff.mp hv)) := by
  simp only [leftChild]
@[simp] theorem leftChild_right {h : ℕ} (u : PerfectBinaryTreeVertex h)
    (hv : (PerfectBinaryTreeVertex.right u).depth < h + 1) :
    leftChild (.right u) hv = .right (leftChild u (Nat.succ_lt_succ_iff.mp hv)) := by
  simp only [leftChild]
@[simp] theorem rightChild_root {h : ℕ}
    (hv : (.root : PerfectBinaryTreeVertex (h + 1)).depth < h + 1) :
    rightChild .root hv = .right .root := by simp only [rightChild]
@[simp] theorem rightChild_left {h : ℕ} (u : PerfectBinaryTreeVertex h)
    (hv : (PerfectBinaryTreeVertex.left u).depth < h + 1) :
    rightChild (.left u) hv = .left (rightChild u (Nat.succ_lt_succ_iff.mp hv)) := by
  simp only [rightChild]
@[simp] theorem rightChild_right {h : ℕ} (u : PerfectBinaryTreeVertex h)
    (hv : (PerfectBinaryTreeVertex.right u).depth < h + 1) :
    rightChild (.right u) hv = .right (rightChild u (Nat.succ_lt_succ_iff.mp hv)) := by
  simp only [rightChild]

@[simp] theorem depth_leftChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (leftChild v hv).depth = v.depth + 1 := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v <;> simp [ih]

@[simp] theorem depth_rightChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (rightChild v hv).depth = v.depth + 1 := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v <;> simp [ih]

@[simp] theorem horizIdx_leftChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    horizIdx (leftChild v hv) = 2 * horizIdx v := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v with
    | root => simp | left u => simp [ih u _]
    | right u => simp [ih u _, pow_succ']; omega

@[simp] theorem horizIdx_rightChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    horizIdx (rightChild v hv) = 2 * horizIdx v + 1 := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v with
    | root => simp | left u => simp [ih u _]
    | right u => simp [ih u _, pow_succ']; omega

/-- The left child of any non-leaf vertex is distinct from the root. -/
theorem leftChild_ne_root {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    leftChild v hv ≠ .root := fun heq ↦ by
  have := congrArg PerfectBinaryTreeVertex.depth heq; simp at this

/-- The right child of any non-leaf vertex is distinct from the root. -/
theorem rightChild_ne_root {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    rightChild v hv ≠ .root := fun heq ↦ by
  have := congrArg PerfectBinaryTreeVertex.depth heq; simp at this

/-- The left and right children of any non-leaf vertex are distinct. -/
theorem leftChild_ne_rightChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    leftChild v hv ≠ rightChild v hv := fun heq ↦ by
  have h1 := congrArg horizIdx heq; rw [horizIdx_leftChild, horizIdx_rightChild] at h1; omega

@[simp] theorem parent_leftChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (leftChild v hv).parent = v := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v with
    | root => simp
    | left u => rw [leftChild_left, PerfectBinaryTreeVertex.parent_left_of_ne_root
        (leftChild_ne_root u _), ih u _]
    | right u => rw [leftChild_right, PerfectBinaryTreeVertex.parent_right_of_ne_root
        (leftChild_ne_root u _), ih u _]

@[simp] theorem parent_rightChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (rightChild v hv).parent = v := by
  induction h with | zero => cases v; simp at hv | succ h ih => cases v with
    | root => simp
    | left u => rw [rightChild_left, PerfectBinaryTreeVertex.parent_left_of_ne_root
        (rightChild_ne_root u _), ih u _]
    | right u => rw [rightChild_right, PerfectBinaryTreeVertex.parent_right_of_ne_root
        (rightChild_ne_root u _), ih u _]

/-- Every non-leaf vertex `v` is adjacent to `leftChild v hv`. -/
theorem adj_leftChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (perfectBinaryTree h).Adj v (leftChild v hv) := by
  simpa [parent_leftChild] using
    (PerfectBinaryTreeVertex.adj_parent_of_ne_root (leftChild_ne_root v hv)).symm

/-- Every non-leaf vertex `v` is adjacent to `rightChild v hv`. -/
theorem adj_rightChild {h : ℕ} (v : PerfectBinaryTreeVertex h) (hv : v.depth < h) :
    (perfectBinaryTree h).Adj v (rightChild v hv) := by
  simpa [parent_rightChild] using
    (PerfectBinaryTreeVertex.adj_parent_of_ne_root (rightChild_ne_root v hv)).symm

/-- Adjacency in `perfectBinaryTree h` is equivalent to a parent-child relation. -/
theorem adj_iff_parent {h : ℕ} {u w : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree h).Adj u w ↔
      (u ≠ .root ∧ u.parent = w) ∨ (w ≠ .root ∧ w.parent = u) := by
  induction h with | zero => cases u; cases w; simp | succ h ih =>
    have hL : ∀ x : PerfectBinaryTreeVertex h,
        ((PerfectBinaryTreeVertex.left x).parent = .root ↔ x = .root) ∧
        (∀ y, (PerfectBinaryTreeVertex.left x).parent = .left y ↔ x ≠ .root ∧ x.parent = y) ∧
        (∀ y, (PerfectBinaryTreeVertex.left x).parent ≠ .right y) := fun x ↦ by
      by_cases hx : x = .root
      · subst hx; simp
      · simp [hx, PerfectBinaryTreeVertex.parent_left_of_ne_root hx]
    have hR : ∀ x : PerfectBinaryTreeVertex h,
        ((PerfectBinaryTreeVertex.right x).parent = .root ↔ x = .root) ∧
        (∀ y, (PerfectBinaryTreeVertex.right x).parent = .right y ↔ x ≠ .root ∧ x.parent = y) ∧
        (∀ y, (PerfectBinaryTreeVertex.right x).parent ≠ .left y) := fun x ↦ by
      by_cases hx : x = .root
      · subst hx; simp
      · simp [hx, PerfectBinaryTreeVertex.parent_right_of_ne_root hx]
    cases u <;> cases w <;> simp [ih, hL, hR]

/-- A non-root vertex `w` with `w.parent = v` is either `leftChild v hv` or `rightChild v hv`. -/
theorem eq_leftChild_or_rightChild_of_parent_eq {h : ℕ} {v w : PerfectBinaryTreeVertex h}
    (hw : w ≠ .root) (hp : w.parent = v) (hv : v.depth < h) :
    w = leftChild v hv ∨ w = rightChild v hv := by
  have hd : w.depth = v.depth + 1 := by
    have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hw
    have hwpos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hw
    rw [hp] at hdp; omega
  have hx := horizIdx_parent_of_ne_root hw; rw [hp] at hx
  rcases Nat.even_or_odd (horizIdx w) with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact ext_depth_horizIdx (by simp [hd]) (by rw [horizIdx_leftChild]; omega)
  · right; exact ext_depth_horizIdx (by simp [hd]) (by rw [horizIdx_rightChild]; omega)

/-- Characterization of the neighbors of a vertex `v` with `v.depth < h`. -/
theorem adj_iff_of_depth_lt {h : ℕ} {v w : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (perfectBinaryTree h).Adj v w ↔
      w = leftChild v hv ∨ w = rightChild v hv ∨ (v ≠ .root ∧ w = v.parent) := by
  constructor
  · intro hadj
    rcases adj_iff_parent.mp hadj with ⟨hv0, rfl⟩ | ⟨hw0, hpw⟩
    · exact Or.inr (Or.inr ⟨hv0, rfl⟩)
    · rcases eq_leftChild_or_rightChild_of_parent_eq hw0 hpw hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨hv0, rfl⟩)
    · exact adj_leftChild v hv
    · exact adj_rightChild v hv
    · exact PerfectBinaryTreeVertex.adj_parent_of_ne_root hv0

/-- In `perfectBinaryTree l` (`1 ≤ l`), every depth-`l` vertex is a leaf with unique neighbor
`v.parent`. -/
theorem isLeaf_of_depth_eq {l : ℕ} (hl : 1 ≤ l) {v : PerfectBinaryTreeVertex l}
    (hv : v.depth = l) : (perfectBinaryTree l).IsLeaf v := by
  have hv0 : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv; omega
  refine ⟨v.parent, PerfectBinaryTreeVertex.adj_parent_of_ne_root hv0, fun w hw ↦ ?_⟩
  rcases adj_iff_parent.mp hw with ⟨_, hpu⟩ | ⟨hw0, hpw⟩
  · exact hpu.symm
  · have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hw0
    have hwle := w.depth_le; rw [hpw, hv] at hdp; omega

/-- Neighbor finset of the root of `perfectBinaryTree l` for `1 ≤ l`. -/
theorem neighborFinset_root {l : ℕ} (hl : 1 ≤ l) :
    (perfectBinaryTree l).neighborFinset .root =
      {leftChild (.root : PerfectBinaryTreeVertex l) (by simp; omega),
        rightChild (.root : PerfectBinaryTreeVertex l) (by simp; omega)} := by
  ext w; rw [mem_neighborFinset, adj_iff_of_depth_lt (by simp; omega)]; simp

/-- Neighbor finset of an internal vertex (`0 < v.depth < l`) of `perfectBinaryTree l`. -/
theorem neighborFinset_internal {l : ℕ} {v : PerfectBinaryTreeVertex l}
    (hv0 : 0 < v.depth) (hvl : v.depth < l) :
    (perfectBinaryTree l).neighborFinset v = {leftChild v hvl, rightChild v hvl, v.parent} := by
  have hvne : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv0; omega
  ext w; rw [mem_neighborFinset, adj_iff_of_depth_lt hvl]; simp [hvne]

/-- Induced weight of the root of `perfectBinaryTree l` (`1 ≤ l`) under any labeling `f`. -/
theorem inducedWeight_perfectBinaryTree_root {l : ℕ} (hl : 1 ≤ l)
    (f : (perfectBinaryTree l).EdgeLabeling ℕ) :
    (perfectBinaryTree l).inducedWeight f .root =
      f ⟨s(.root, leftChild (.root : PerfectBinaryTreeVertex l) (by simp; omega)),
          (perfectBinaryTree l).mem_edgeSet.mpr (adj_leftChild .root _)⟩ +
        f ⟨s(.root, rightChild (.root : PerfectBinaryTreeVertex l) (by simp; omega)),
          (perfectBinaryTree l).mem_edgeSet.mpr (adj_rightChild .root _)⟩ := by
  have hlt : (.root : PerfectBinaryTreeVertex l).depth < l := by simp; omega
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
  let a : (perfectBinaryTree l).neighborFinset .root :=
    ⟨leftChild .root hlt, by simp [neighborFinset_root hl]⟩
  let b : (perfectBinaryTree l).neighborFinset .root :=
    ⟨rightChild .root hlt, by simp [neighborFinset_root hl]⟩
  have hatt : ((perfectBinaryTree l).neighborFinset .root).attach = {a, b} := by
    ext ⟨w, hw⟩; simpa [a, b, neighborFinset_root hl] using hw
  rw [hatt, Finset.sum_pair (fun h ↦ leftChild_ne_rightChild .root hlt (congrArg Subtype.val h))]

/-- Induced weight of a leaf (`v.depth = l`, `1 ≤ l`) under any labeling `f`. -/
theorem inducedWeight_perfectBinaryTree_leaf {l : ℕ} (hl : 1 ≤ l)
    {v : PerfectBinaryTreeVertex l} (hv : v.depth = l)
    (f : (perfectBinaryTree l).EdgeLabeling ℕ) :
    (perfectBinaryTree l).inducedWeight f v =
      f ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
          rw [h, PerfectBinaryTreeVertex.depth_root] at hv; omega))⟩ :=
  SimpleGraph.inducedWeight_of_isLeaf f (isLeaf_of_depth_eq hl hv)
    (PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
      rw [h, PerfectBinaryTreeVertex.depth_root] at hv; omega))

/-- Induced weight of an internal vertex (`0 < v.depth < l`) under any labeling `f`. -/
theorem inducedWeight_perfectBinaryTree_internal {l : ℕ} {v : PerfectBinaryTreeVertex l}
    (hv0 : 0 < v.depth) (hvl : v.depth < l)
    (f : (perfectBinaryTree l).EdgeLabeling ℕ) :
    (perfectBinaryTree l).inducedWeight f v =
      f ⟨s(v, leftChild v hvl), (perfectBinaryTree l).mem_edgeSet.mpr (adj_leftChild v hvl)⟩ +
        f ⟨s(v, rightChild v hvl), (perfectBinaryTree l).mem_edgeSet.mpr (adj_rightChild v hvl)⟩ +
        f ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
          (PerfectBinaryTreeVertex.adj_parent_of_ne_root (fun h ↦ by
            rw [h, PerfectBinaryTreeVertex.depth_root] at hv0; omega))⟩ := by
  have hvne : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv0; omega
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
  have hnf := neighborFinset_internal hv0 hvl
  let a : (perfectBinaryTree l).neighborFinset v := ⟨leftChild v hvl, by simp [hnf]⟩
  let b : (perfectBinaryTree l).neighborFinset v := ⟨rightChild v hvl, by simp [hnf]⟩
  let c : (perfectBinaryTree l).neighborFinset v := ⟨v.parent, by simp [hnf]⟩
  have hatt : ((perfectBinaryTree l).neighborFinset v).attach = {a, b, c} := by
    ext ⟨w, hw⟩; simpa [a, b, c, hnf] using hw
  have h12 : a ≠ b := fun h ↦ leftChild_ne_rightChild v hvl (congrArg Subtype.val h)
  have h13 : a ≠ c := fun h ↦ by
    have hd := congrArg PerfectBinaryTreeVertex.depth (congrArg Subtype.val h)
    rw [depth_leftChild, PerfectBinaryTreeVertex.depth_parent_of_ne_root hvne] at hd; omega
  have h23 : b ≠ c := fun h ↦ by
    have hd := congrArg PerfectBinaryTreeVertex.depth (congrArg Subtype.val h)
    rw [depth_rightChild, PerfectBinaryTreeVertex.depth_parent_of_ne_root hvne] at hd; omega
  rw [hatt, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]

end Coords

/-! ### 2. Equations (1)–(2) and Vertex/Edge Bijections -/

section EquationsOneTwo

private def pbtFromCoords : (l d idx : ℕ) → d ≤ l → idx < 2 ^ d → PerfectBinaryTreeVertex l
  | _, 0, _, _, _ => .root
  | 0, d + 1, _, hdl, _ => False.elim (by omega)
  | l + 1, d + 1, idx, hdl, hi =>
    if hlt : idx < 2 ^ d then
      .left (pbtFromCoords l d idx (Nat.succ_le_succ_iff.mp hdl) hlt)
    else
      .right (pbtFromCoords l d (idx - 2 ^ d) (Nat.succ_le_succ_iff.mp hdl)
        (by rw [pow_succ'] at hi; omega))

private lemma depth_pbtFromCoords {l d idx : ℕ} (hdl : d ≤ l) (hi : idx < 2 ^ d) :
    (pbtFromCoords l d idx hdl hi).depth = d := by
  induction d generalizing l idx with
  | zero => cases l <;> (unfold pbtFromCoords; rfl)
  | succ d ih =>
    cases l with | zero => omega | succ l =>
      unfold pbtFromCoords; split_ifs with hlt
      · rw [PerfectBinaryTreeVertex.depth_left, ih (Nat.succ_le_succ_iff.mp hdl) hlt]
      · rw [PerfectBinaryTreeVertex.depth_right, ih (Nat.succ_le_succ_iff.mp hdl)]

private lemma horizIdx_pbtFromCoords {l d idx : ℕ} (hdl : d ≤ l) (hi : idx < 2 ^ d) :
    horizIdx (pbtFromCoords l d idx hdl hi) = idx := by
  induction d generalizing l idx with
  | zero =>
    have hidx : idx = 0 := by simpa using hi
    cases l <;> (unfold pbtFromCoords; simp [hidx])
  | succ d ih =>
    cases l with | zero => omega | succ l =>
      unfold pbtFromCoords; split_ifs with hlt
      · rw [horizIdx_left, ih (Nat.succ_le_succ_iff.mp hdl) hlt]
      · rw [horizIdx_right, depth_pbtFromCoords (Nat.succ_le_succ_iff.mp hdl),
          ih (Nat.succ_le_succ_iff.mp hdl)]
        omega

/-- Bijection between vertices of `perfectBinaryTree l` and depth-horizontal pairs. -/
def pbtVertexEquiv (l : ℕ) :
    PerfectBinaryTreeVertex l ≃ Σ d : Fin (l + 1), Fin (2 ^ d.val) where
  toFun v := ⟨⟨v.depth, Nat.lt_succ_of_le v.depth_le⟩, ⟨horizIdx v, horizIdx_lt v⟩⟩
  invFun p := pbtFromCoords l p.1.val p.2.val (Nat.lt_succ_iff.mp p.1.isLt) p.2.isLt
  left_inv v := ext_depth_horizIdx
    (depth_pbtFromCoords (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le v.depth_le)) (horizIdx_lt v))
    (horizIdx_pbtFromCoords (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le v.depth_le)) (horizIdx_lt v))
  right_inv p := by
    rcases p with ⟨⟨d, hd⟩, ⟨idx, hi⟩⟩
    ext
    · exact depth_pbtFromCoords (Nat.lt_succ_iff.mp hd) hi
    · simp only [Fin.val_mk]
      exact (Fin.heq_ext_iff (congrArg (2 ^ ·)
        (depth_pbtFromCoords (Nat.lt_succ_iff.mp hd) hi))).mpr
        (horizIdx_pbtFromCoords (Nat.lt_succ_iff.mp hd) hi)

@[simp] theorem pbtVertexEquiv_apply (l : ℕ) (v : PerfectBinaryTreeVertex l) :
    pbtVertexEquiv l v =
      ⟨⟨v.depth, Nat.lt_succ_of_le v.depth_le⟩, ⟨horizIdx v, horizIdx_lt v⟩⟩ := by
  unfold pbtVertexEquiv; rfl

/-- Total number of vertices in `perfectBinaryTree l` expressed as a geometric sum. -/
theorem eq1_vertex_count (l : ℕ) :
    Fintype.card (PerfectBinaryTreeVertex l) = ∑ i ∈ Finset.range (l + 1), 2 ^ i := by
  rw [Fintype.card_congr (pbtVertexEquiv l), Fintype.card_sigma]
  simp [Fin.sum_univ_eq_sum_range]

/-- Closed form for the vertex-count sum: `∑ i ∈ Finset.range (l + 1), 2 ^ i = 2 ^ (l + 1) - 1`. -/
theorem eq1_sum_pow_two (l : ℕ) :
    ∑ i ∈ Finset.range (l + 1), 2 ^ i = 2 ^ (l + 1) - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, pow_succ', pow_succ']
    have hpow : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow; omega

/-- For `l ≥ 1`, `2 ^ l` counts only the leaves at depth `l`, strictly less than the total vertex
count `2 ^ (l + 1) - 1`. -/
theorem pbt_card_ne_two_pow {l : ℕ} (hl : 1 ≤ l) :
    Fintype.card (PerfectBinaryTreeVertex l) ≠ 2 ^ l := by
  rw [card_perfectBinaryTreeVertex, pow_succ']
  have hpow : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hl
  omega

/-- The number of leaves (vertices at depth `l`) in `perfectBinaryTree l` is `2 ^ l`. -/
theorem pbt_leaf_count (l : ℕ) :
    Fintype.card {v : PerfectBinaryTreeVertex l // v.depth = l} = 2 ^ l := by
  classical
  let e : {v : PerfectBinaryTreeVertex l // v.depth = l} ≃ Fin (2 ^ l) :=
    { toFun := fun v ↦ ⟨horizIdx v.1, lt_of_lt_of_eq (horizIdx_lt v.1) (by rw [v.2])⟩
      invFun := fun i ↦ ⟨pbtFromCoords l l i.1 le_rfl i.2, depth_pbtFromCoords le_rfl i.2⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (ext_depth_horizIdx
        ((depth_pbtFromCoords le_rfl (lt_of_lt_of_eq (horizIdx_lt v) (by rw [hv]))).trans hv.symm)
        (horizIdx_pbtFromCoords le_rfl (lt_of_lt_of_eq (horizIdx_lt v) (by rw [hv]))))
      right_inv := fun i ↦ Fin.ext (horizIdx_pbtFromCoords le_rfl i.isLt) }
  rw [Fintype.card_congr e, Fintype.card_fin]

private def edgeChildAux {l : ℕ} (u w : PerfectBinaryTreeVertex l) : PerfectBinaryTreeVertex l :=
  if u.depth = w.depth then .root else if u.depth < w.depth then w else u

private lemma edgeChildAux_symm {l : ℕ} (u w : PerfectBinaryTreeVertex l) :
    edgeChildAux u w = edgeChildAux w u := by
  unfold edgeChildAux; split_ifs <;> first | rfl | omega

private lemma edgeChildAux_parent_eq {l : ℕ} {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    edgeChildAux v v.parent = v ∧ edgeChildAux v.parent v = v := by
  have hvpos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hv
  have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hv
  unfold edgeChildAux
  refine ⟨?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

private lemma edgeChildAux_spec {l : ℕ} {u w : PerfectBinaryTreeVertex l}
    (hadj : (perfectBinaryTree l).Adj u w) :
    edgeChildAux u w ≠ .root ∧ u.depth ≠ w.depth ∧
      (edgeChildAux u w).parent = (if u.depth < w.depth then u else w) := by
  rcases adj_iff_parent.mp hadj with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
  · have hupos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hu
    have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hu
    rw [(edgeChildAux_parent_eq hu).1]; split_ifs <;> first | exact ⟨hu, by omega, rfl⟩ | omega
  · have hwpos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hw
    have hdp := PerfectBinaryTreeVertex.depth_parent_of_ne_root hw
    rw [(edgeChildAux_parent_eq hw).2]; split_ifs <;> first | exact ⟨hw, by omega, rfl⟩ | omega

/-- Bijection between edges of `perfectBinaryTree l` and non-root vertices. -/
def pbtEdgeEquivRootSub (l : ℕ) :
    (perfectBinaryTree l).edgeSet ≃ {v : PerfectBinaryTreeVertex l // v ≠ .root} where
  toFun e :=
    ⟨Sym2.lift ⟨edgeChildAux, edgeChildAux_symm⟩ e.1, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with
      | _ u w => exact (edgeChildAux_spec ((perfectBinaryTree l).mem_edgeSet.mp he)).1⟩
  invFun v := ⟨s(v.1, v.1.parent),
    (perfectBinaryTree l).mem_edgeSet.mpr (PerfectBinaryTreeVertex.adj_parent_of_ne_root v.2)⟩
  left_inv e := by
    rcases e with ⟨e, he⟩; apply Subtype.ext; induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨_, hne, hp⟩ := edgeChildAux_spec ((perfectBinaryTree l).mem_edgeSet.mp he)
      change s(edgeChildAux u w, (edgeChildAux u w).parent) = s(u, w)
      rw [hp]; unfold edgeChildAux; split_ifs <;> first | rfl | exact Sym2.eq_swap | omega
  right_inv v := Subtype.ext (edgeChildAux_parent_eq v.2).1

@[simp] theorem pbtEdgeEquivRootSub_symm_apply (l : ℕ)
    (v : {v : PerfectBinaryTreeVertex l // v ≠ .root}) :
    ((pbtEdgeEquivRootSub l).symm v).1 = s(v.1, v.1.parent) := by
  unfold pbtEdgeEquivRootSub; rfl

@[simp] theorem pbtEdgeEquivRootSub_apply_parent {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    (pbtEdgeEquivRootSub l ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩).1 = v :=
  congrArg Subtype.val ((pbtEdgeEquivRootSub l).right_inv ⟨v, hv⟩)

@[simp] theorem pbtEdgeEquivRootSub_apply_parent_symm {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    (pbtEdgeEquivRootSub l ⟨s(v.parent, v), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv).symm⟩).1 = v := by
  have heq : (⟨s(v.parent, v), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv).symm⟩ :
      (perfectBinaryTree l).edgeSet) =
      ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩ := Subtype.ext Sym2.eq_swap
  rw [heq, pbtEdgeEquivRootSub_apply_parent hv]

/-- The total number of edges in `perfectBinaryTree l` equals `2 ^ (l + 1) - 2`. -/
theorem eq2_edge_count (l : ℕ) :
    (perfectBinaryTree l).edgeSet.ncard = 2 ^ (l + 1) - 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_edgeFinset_perfectBinaryTree]

end EquationsOneTwo

/-! ### 3. Bottom-to-Top Left-to-Right Edge Ordering and Equations (3)–(6) -/

section EdgeOrderingAndWeights

/-- Zero-based edge index of `{v, v.parent}` in bottom-to-top left-to-right order. -/
def pbtEdgeIdx {l : ℕ} (v : PerfectBinaryTreeVertex l) : ℕ :=
  (2 ^ (l + 1) - 2 ^ (v.depth + 1)) + horizIdx v

lemma pbtEdgeIdx_def {l : ℕ} (v : PerfectBinaryTreeVertex l) :
    pbtEdgeIdx v = (2 ^ (l + 1) - 2 ^ (v.depth + 1)) + horizIdx v := by unfold pbtEdgeIdx; rfl

/-- Every non-root vertex `v` has edge index strictly below `2 ^ (l + 1) - 2`. -/
theorem pbtEdgeIdx_lt {l : ℕ} {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    pbtEdgeIdx v < 2 ^ (l + 1) - 2 := by
  rw [pbtEdgeIdx_def]
  have hvpos := PerfectBinaryTreeVertex.depth_pos_of_ne_root hv
  have hvle := v.depth_le; have hlt := horizIdx_lt v
  have h2le : 2 ≤ 2 ^ v.depth := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hvpos
  have hpow : 2 ^ (v.depth + 1) ≤ 2 ^ (l + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hvle)
  rw [pow_succ'] at hpow ⊢; omega

/-- Strictly increasing bottom-to-top left-to-right order characterization of `pbtEdgeIdx`. -/
theorem pbtEdgeIdx_lt_iff {l : ℕ} {u v : PerfectBinaryTreeVertex l} :
    pbtEdgeIdx u < pbtEdgeIdx v ↔
      v.depth < u.depth ∨ (u.depth = v.depth ∧ horizIdx u < horizIdx v) := by
  rw [pbtEdgeIdx_def, pbtEdgeIdx_def]
  have hu_lt := horizIdx_lt u; have hv_lt := horizIdx_lt v
  have hule := u.depth_le; have hvle := v.depth_le
  have h2u : 2 ^ (u.depth + 1) ≤ 2 ^ (l + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hule)
  have h2v : 2 ^ (v.depth + 1) ≤ 2 ^ (l + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hvle)
  rcases lt_trichotomy v.depth u.depth with hvu | huv | huv
  · have h1 : 2 ^ (v.depth + 1) ≤ 2 ^ u.depth := Nat.pow_le_pow_right (by omega) hvu
    have hp : 2 ^ (u.depth + 1) = 2 * 2 ^ u.depth := by rw [pow_succ']
    exact ⟨fun _ ↦ Or.inl hvu, fun _ ↦ by omega⟩
  · simp [huv]
  · have h1 : 2 ^ (u.depth + 1) ≤ 2 ^ v.depth := Nat.pow_le_pow_right (by omega) huv
    have hp : 2 ^ (v.depth + 1) = 2 * 2 ^ v.depth := by rw [pow_succ']
    exact ⟨fun _ ↦ by omega, fun hbad ↦ by rcases hbad with hbad | ⟨hbad, _⟩ <;> omega⟩

/-- `pbtEdgeIdx` is injective on `PerfectBinaryTreeVertex l`. -/
theorem pbtEdgeIdx_inj {l : ℕ} {u v : PerfectBinaryTreeVertex l}
    (heq : pbtEdgeIdx u = pbtEdgeIdx v) : u = v := by
  by_contra hne
  by_cases hd : u.depth = v.depth
  · exact hne (ext_depth_horizIdx hd (by simp only [pbtEdgeIdx_def, hd] at heq; omega))
  · rcases Nat.lt_or_gt_of_ne hd with hlt | hgt
    · have := (pbtEdgeIdx_lt_iff (u := v) (v := u)).mpr (Or.inl hlt); omega
    · have := (pbtEdgeIdx_lt_iff (u := u) (v := v)).mpr (Or.inl hgt); omega

@[simp] theorem pbtEdgeIdx_left_root {l : ℕ} :
    pbtEdgeIdx (PerfectBinaryTreeVertex.left (.root : PerfectBinaryTreeVertex l)) =
      2 ^ (l + 2) - 4 := by
  rw [pbtEdgeIdx_def, horizIdx_left, horizIdx_root, PerfectBinaryTreeVertex.depth_left,
    PerfectBinaryTreeVertex.depth_root]; norm_num

@[simp] theorem pbtEdgeIdx_right_root {l : ℕ} :
    pbtEdgeIdx (PerfectBinaryTreeVertex.right (.root : PerfectBinaryTreeVertex l)) =
      2 ^ (l + 2) - 3 := by
  rw [pbtEdgeIdx_def, horizIdx_right, horizIdx_root, PerfectBinaryTreeVertex.depth_right,
    PerfectBinaryTreeVertex.depth_root]
  have h4 : 4 ≤ 2 ^ (l + 2) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ l + 2)
  change 2 ^ (l + 2) - 4 + 1 = 2 ^ (l + 2) - 3; omega

/-- For a leaf (`v.depth = l`), `pbtEdgeIdx v` equals `horizIdx v`. -/
theorem pbtEdgeIdx_of_depth_eq {l : ℕ} {v : PerfectBinaryTreeVertex l} (hv : v.depth = l) :
    pbtEdgeIdx v = horizIdx v := by simp [pbtEdgeIdx_def, hv]

/-- The left child edge precedes the right child edge in `pbtEdgeIdx`. -/
theorem pbtEdgeIdx_leftChild_lt_rightChild {l : ℕ} (v : PerfectBinaryTreeVertex l)
    (hvl : v.depth < l) : pbtEdgeIdx (leftChild v hvl) < pbtEdgeIdx (rightChild v hvl) :=
  pbtEdgeIdx_lt_iff.mpr (Or.inr ⟨by simp, by simp⟩)

/-- The right child edge precedes the parent edge `v` in `pbtEdgeIdx`. -/
theorem pbtEdgeIdx_rightChild_lt_self {l : ℕ} (v : PerfectBinaryTreeVertex l)
    (hvl : v.depth < l) : pbtEdgeIdx (rightChild v hvl) < pbtEdgeIdx v :=
  pbtEdgeIdx_lt_iff.mpr (Or.inl (by simp))

/-- The left child edge precedes the parent edge `v` in `pbtEdgeIdx`. -/
theorem pbtEdgeIdx_leftChild_lt_self {l : ℕ} (v : PerfectBinaryTreeVertex l)
    (hvl : v.depth < l) : pbtEdgeIdx (leftChild v hvl) < pbtEdgeIdx v :=
  lt_trans (pbtEdgeIdx_leftChild_lt_rightChild v hvl) (pbtEdgeIdx_rightChild_lt_self v hvl)

/-- Every non-leaf vertex `v` (`v.depth < l`) has `2 ^ l ≤ pbtEdgeIdx v`. -/
theorem two_pow_le_pbtEdgeIdx_of_depth_lt {l : ℕ} {v : PerfectBinaryTreeVertex l}
    (hvl : v.depth < l) : 2 ^ l ≤ pbtEdgeIdx v := by
  rw [pbtEdgeIdx_def]
  have h1 : 2 ^ (v.depth + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hvl
  rw [pow_succ']; omega

/-- Bijection between `(perfectBinaryTree l).edgeSet` and `Fin (perfectBinaryTree l).edgeSet.ncard`
ordered bottom-to-top and left-to-right via `pbtEdgeIdx`. -/
noncomputable def pbtEdgeFinEquiv (l : ℕ) :
    (perfectBinaryTree l).edgeSet ≃ Fin (perfectBinaryTree l).edgeSet.ncard := by
  classical
  let g : {v : PerfectBinaryTreeVertex l // v ≠ .root} → Fin (2 ^ (l + 1) - 2) :=
    fun v ↦ ⟨pbtEdgeIdx v.1, pbtEdgeIdx_lt v.2⟩
  have hginj : Function.Injective g := fun _ _ h ↦ Subtype.ext (pbtEdgeIdx_inj (congrArg Fin.val h))
  have hcard : Fintype.card {v : PerfectBinaryTreeVertex l // v ≠ .root} =
      Fintype.card (Fin (2 ^ (l + 1) - 2)) := by
    rw [← Fintype.card_congr (pbtEdgeEquivRootSub l), Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, eq2_edge_count]
  exact ((pbtEdgeEquivRootSub l).trans (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩))).trans
    (Fin.castOrderIso (eq2_edge_count l).symm).toEquiv

@[simp] theorem pbtEdgeFinEquiv_apply_val (l : ℕ) (e : (perfectBinaryTree l).edgeSet) :
    (pbtEdgeFinEquiv l e).val = pbtEdgeIdx (pbtEdgeEquivRootSub l e).1 := by
  unfold pbtEdgeFinEquiv; rfl

/-- Evaluation of `pbtEdgeFinEquiv` on an edge `{v, v.parent}` (`v ≠ .root`). -/
theorem pbtEdgeFinEquiv_apply_parent {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    (pbtEdgeFinEquiv l ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩).val = pbtEdgeIdx v := by
  rw [pbtEdgeFinEquiv_apply_val, pbtEdgeEquivRootSub_apply_parent hv]

/-- The bottom-to-top left-to-right consecutive prime edge labeling on `perfectBinaryTree l`. -/
noncomputable def pbtPrimeLabeling (l : ℕ) : (perfectBinaryTree l).EdgeLabeling ℕ :=
  fun e ↦ nthPrime (pbtEdgeFinEquiv l e).val

lemma pbtPrimeLabeling_def (l : ℕ) :
    pbtPrimeLabeling l = fun e ↦ nthPrime (pbtEdgeFinEquiv l e).val := by
  unfold pbtPrimeLabeling; rfl

@[simp] theorem pbtPrimeLabeling_apply (l : ℕ) (e : (perfectBinaryTree l).edgeSet) :
    pbtPrimeLabeling l e = nthPrime (pbtEdgeFinEquiv l e).val := by
  unfold pbtPrimeLabeling; rfl

/-- Evaluation of `pbtPrimeLabeling l` on the edge `{v, v.parent}`. -/
theorem pbtPrimeLabeling_edge_parent {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    pbtPrimeLabeling l ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩ = nthPrime (pbtEdgeIdx v) := by
  rw [pbtPrimeLabeling_apply, pbtEdgeFinEquiv_apply_parent hv]

/-- Evaluation of `pbtPrimeLabeling l` on the reversed edge `{v.parent, v}`. -/
theorem pbtPrimeLabeling_parent_edge {l : ℕ}
    {v : PerfectBinaryTreeVertex l} (hv : v ≠ .root) :
    pbtPrimeLabeling l ⟨s(v.parent, v), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv).symm⟩ = nthPrime (pbtEdgeIdx v) := by
  have heq : (⟨s(v.parent, v), (perfectBinaryTree l).mem_edgeSet.mpr
      (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv).symm⟩ :
      (perfectBinaryTree l).edgeSet) = ⟨s(v, v.parent), (perfectBinaryTree l).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root hv)⟩ := Subtype.ext Sym2.eq_swap
  rw [heq, pbtPrimeLabeling_edge_parent hv]

/-- `pbtPrimeLabeling l` bijects edges onto the first `2^(l+1)-2` primes. -/
theorem isConsecutivePrimeEdgeLabeling_pbtPrimeLabeling (l : ℕ) :
    IsConsecutivePrimeEdgeLabeling (perfectBinaryTree l) (pbtPrimeLabeling l) := by
  rw [pbtPrimeLabeling_def]; exact isConsecutivePrimeEdgeLabeling_of_equiv (pbtEdgeFinEquiv l)

private lemma pbtPrimeLabeling_child_edge {l : ℕ} {v w : PerfectBinaryTreeVertex l}
    (hw : w ≠ .root) (hp : w.parent = v) (hadj : (perfectBinaryTree l).Adj v w) :
    pbtPrimeLabeling l ⟨s(v, w), (perfectBinaryTree l).mem_edgeSet.mpr hadj⟩ =
      nthPrime (pbtEdgeIdx w) := by
  have heq : (⟨s(v, w), (perfectBinaryTree l).mem_edgeSet.mpr hadj⟩ :
      (perfectBinaryTree l).edgeSet) = ⟨s(w.parent, w), (perfectBinaryTree l).mem_edgeSet.mpr
        (PerfectBinaryTreeVertex.adj_parent_of_ne_root hw).symm⟩ := by subst hp; rfl
  rw [heq, pbtPrimeLabeling_parent_edge hw]

/-- Root weight formula under `pbtPrimeLabeling l` for `1 ≤ l`. -/
theorem inducedWeight_pbtPrimeLabeling_root {l : ℕ} (hl : 1 ≤ l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) .root =
      nthPrime (2 ^ (l + 1) - 4) + nthPrime (2 ^ (l + 1) - 3) := by
  have hlt : (.root : PerfectBinaryTreeVertex l).depth < l := by simp; omega
  rw [inducedWeight_perfectBinaryTree_root hl,
    pbtPrimeLabeling_child_edge (leftChild_ne_root .root hlt) (parent_leftChild .root hlt)
      (adj_leftChild .root hlt),
    pbtPrimeLabeling_child_edge (rightChild_ne_root .root hlt) (parent_rightChild .root hlt)
      (adj_rightChild .root hlt),
    pbtEdgeIdx_def, pbtEdgeIdx_def]
  have h4 : 4 ≤ 2 ^ (l + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ l + 1)
  simp only [depth_leftChild, depth_rightChild, horizIdx_leftChild, horizIdx_rightChild,
    PerfectBinaryTreeVertex.depth_root, horizIdx_root, mul_zero, zero_add, add_zero]
  norm_num; omega

/-- Leaf weight formula (`v.depth = l`, `1 ≤ l`) under `pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_leaf {l : ℕ} (hl : 1 ≤ l)
    {v : PerfectBinaryTreeVertex l} (hv : v.depth = l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v = nthPrime (horizIdx v) := by
  have hvne : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv; omega
  rw [inducedWeight_perfectBinaryTree_leaf hl hv, pbtPrimeLabeling_edge_parent hvne,
    pbtEdgeIdx_of_depth_eq hv]

/-- Induced weight of any internal vertex (`0 < v.depth < l`) under `pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_internal {l : ℕ} {v : PerfectBinaryTreeVertex l}
    (hv0 : 0 < v.depth) (hvl : v.depth < l) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v =
      nthPrime (pbtEdgeIdx (leftChild v hvl)) + nthPrime (pbtEdgeIdx (rightChild v hvl)) +
        nthPrime (pbtEdgeIdx v) := by
  have hvne : v ≠ .root := fun h ↦ by rw [h, PerfectBinaryTreeVertex.depth_root] at hv0; omega
  rw [inducedWeight_perfectBinaryTree_internal hv0 hvl,
    pbtPrimeLabeling_child_edge (leftChild_ne_root v hvl) (parent_leftChild v hvl)
      (adj_leftChild v hvl),
    pbtPrimeLabeling_child_edge (rightChild_ne_root v hvl) (parent_rightChild v hvl)
      (adj_rightChild v hvl),
    pbtPrimeLabeling_edge_parent hvne]

/-- Second-to-last level weight formula (`v.depth = l - 1`, `2 ≤ l`) under `pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_secondToLast {l : ℕ} (hl : 2 ≤ l)
    {v : PerfectBinaryTreeVertex l} (hv : v.depth = l - 1) :
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v =
      nthPrime (2 * horizIdx v) + nthPrime (2 * horizIdx v + 1) +
        nthPrime (2 ^ l + horizIdx v) := by
  have hv0 : 0 < v.depth := by omega
  have hvl : v.depth < l := by omega
  rw [inducedWeight_pbtPrimeLabeling_internal hv0 hvl]
  simp only [pbtEdgeIdx_def, depth_leftChild, depth_rightChild, horizIdx_leftChild,
    horizIdx_rightChild, hv, Nat.sub_add_cancel (by omega : 1 ≤ l), Nat.sub_self, Nat.zero_add]
  rw [show 2 ^ (l + 1) - 2 ^ l + horizIdx v = 2 ^ l + horizIdx v by rw [pow_succ']; omega]

private lemma sum_range_pow_two_sub {l m : ℕ} (hm : m ≤ l + 1) :
    ∑ i ∈ Finset.range m, 2 ^ (l - i) = 2 ^ (l + 1) - 2 ^ (l + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hpow_le : 2 ^ (l + 1 - m) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : l + 1 - m = (l - m) + 1 := by omega
    rw [hstep, pow_succ'] at hpow_le ⊢
    rw [show l + 1 - (m + 1) = l - m by omega]; omega

/-- Internal-level weight formula for `k = l - v.depth` (`2 ≤ k ≤ l - 1`, `3 ≤ l`) under
`pbtPrimeLabeling l`. -/
theorem inducedWeight_pbtPrimeLabeling_internalLevel {l : ℕ} (hl : 3 ≤ l)
    {v : PerfectBinaryTreeVertex l} (hv0 : 0 < v.depth) (hvl : v.depth + 2 ≤ l) :
    let k := l - v.depth
    (perfectBinaryTree l).inducedWeight (pbtPrimeLabeling l) v =
      nthPrime ((2 * horizIdx v) + ∑ i ∈ Finset.range (k - 1), 2 ^ (l - i)) +
        nthPrime ((2 * horizIdx v + 1) + ∑ i ∈ Finset.range (k - 1), 2 ^ (l - i)) +
        nthPrime ((∑ i ∈ Finset.range k, 2 ^ (l - i)) + horizIdx v) := by
  intro k
  have hpos : 0 < l := Nat.lt_of_lt_of_le (by omega) hl
  have hvl' : v.depth < l := by omega
  have hs1 : ∑ i ∈ Finset.range (k - 1), 2 ^ (l - i) = 2 ^ (l + 1) - 2 ^ (v.depth + 2) := by
    rw [sum_range_pow_two_sub (by omega), show l + 1 - (k - 1) = v.depth + 2 by omega]
  have hs2 : ∑ i ∈ Finset.range k, 2 ^ (l - i) = 2 ^ (l + 1) - 2 ^ (v.depth + 1) := by
    rw [sum_range_pow_two_sub (by omega), show l + 1 - k = v.depth + 1 by omega]
  rw [inducedWeight_pbtPrimeLabeling_internal hv0 hvl', hs1, hs2, pbtEdgeIdx_def, pbtEdgeIdx_def,
    pbtEdgeIdx_def, depth_leftChild, depth_rightChild, horizIdx_leftChild, horizIdx_rightChild,
    show v.depth + 1 + 1 = v.depth + 2 by omega,
    add_comm (2 ^ (l + 1) - 2 ^ (v.depth + 2)) (2 * horizIdx v),
    add_comm (2 ^ (l + 1) - 2 ^ (v.depth + 2)) (2 * horizIdx v + 1)]

end EdgeOrderingAndWeights

end Papers.arxiv_2403_17969
