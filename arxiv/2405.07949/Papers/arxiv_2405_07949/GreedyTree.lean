module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete `d`-ary Trees, Greedy Monotonicity, and Bucket-Arrival Coupling (Section 4.1)

This module provides the foundational combinatorial infrastructure for Section 4.1
(`sec:lb-greedy`, `main.tex:372-453`) of `arXiv:2405.07949`:

* Complete `d`-ary rooted trees `completeTreeGraph d k` of depth `k`, proved to be trees
  (`SimpleGraph.IsTree`) with exact node count `∑_{j=0}^k d^j`.
* The `Greedy` online graph balancing algorithm (`main.tex:376`), breaking ties uniformly at random
  via independent per-edge coins `c : Sym2 V → Bool`.
* **Pointwise Monotonicity of Greedy** (`main.tex:445`): inserting extra edges into an arrival
  sequence can only increase every vertex's load pointwise under the same coin flips.
* **Exact Bucket-Arrival Coupling** (`main.tex:393-394`): lexicographic sorting `lexPerm b τ` of
  independent uniform bucket assignments `b : E → Fin k` and tie-breaking permutations
  `τ : Equiv.Perm E` pushes forward to the exact uniform distribution on edge arrival orders
  `Fin m ≃ E`.

## Main definitions

* `Papers.arxiv_2405_07949.TreeNode`, `completeTreeGraph`: vertices and graph of the complete
  `d`-ary tree of depth `k`.
* `Papers.arxiv_2405_07949.greedyStep`, `greedyLoadFrom`, `greedyLoadList`,
  `greedyOrientation`: the greedy online graph-balancing algorithm with fair tie-breaking coins.
* `Papers.arxiv_2405_07949.lexPerm`: exact coupling from bucket arrival times to permutations.

## Main results

* `Papers.arxiv_2405_07949.isTree_completeTreeGraph`: `completeTreeGraph d k` is a tree.
* `Papers.arxiv_2405_07949.greedyLoadList_mono_sublist`: pointwise monotonicity of `Greedy` under
  edge-sequence sublists (`main.tex:445`).
* `Papers.arxiv_2405_07949.lexPerm_fiber_card`: every arrival order has the exact same fiber size
  under `lexPerm`.
-/

public section

namespace Papers.arxiv_2405_07949

/-! ### Complete `d`-ary rooted tree of depth `k` (`main.tex:381, 385`) -/

/-- A node in the complete `d`-ary rooted tree of depth `k`: a depth `j ≤ k` together with a
child-index path `Fin j → Fin d` from the root. -/
abbrev TreeNode (d k : ℕ) : Type :=
  Σ j : Fin (k + 1), (Fin j.1 → Fin d)

/-- The root of `TreeNode d k` (depth `0`, height `k`). -/
@[expose] def rootNode (d k : ℕ) : TreeNode d k :=
  ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩

/-- Depth of a node (distance from root; `0` at root, `k` at leaves). -/
@[expose] def nodeDepth {d k : ℕ} (u : TreeNode d k) : ℕ := u.1.1

/-- Height of a node (`main.tex:385`: distance to a leaf; `k` at root, `0` at leaves). -/
@[expose] def nodeHeight {d k : ℕ} (u : TreeNode d k) : ℕ := k - u.1.1

/-- The `c`-th child of a non-leaf node `u` (with `u.1.1 < k`). -/
@[expose] def childNode {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) : TreeNode d k :=
  ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩, Fin.snoc u.2 c⟩

/-- The unique parent of a non-root node `v` (with `0 < v.1.1`). -/
def parentNode {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) : TreeNode d k :=
  ⟨⟨v.1.1 - 1, by omega⟩, fun i : Fin (v.1.1 - 1) => v.2 ⟨i.1, by omega⟩⟩

/-- The child index of a non-root node `v` in its parent's list of children. -/
def childIndex {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) : Fin d :=
  v.2 ⟨v.1.1 - 1, by omega⟩

/-- Depth of `rootNode` is `0`. -/
theorem rootNode_depth (d k : ℕ) : (rootNode d k).1.1 = 0 := by
  rfl

/-- Depth of `childNode` is `u.1.1 + 1`. -/
theorem childNode_depth {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    (childNode u hu c).1.1 = u.1.1 + 1 := by
  rfl

/-- Prefix path coordinates of `childNode u hu c` agree with `u.2`. -/
theorem childNode_snd_lt {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d)
    (i : ℕ) (hi : i < u.1.1) :
    (childNode u hu c).2 ⟨i, by rw [childNode_depth]; omega⟩ = u.2 ⟨i, hi⟩ := by
  simp only [childNode, Fin.snoc, hi, ↓reduceDIte, cast_eq]
  rfl

/-- Last path coordinate of `childNode u hu c` is `c`. -/
theorem childNode_snd_last {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    (childNode u hu c).2 ⟨u.1.1, by rw [childNode_depth]; omega⟩ = c := by
  simp only [childNode, Fin.snoc, lt_self_iff_false, ↓reduceDIte, cast_eq]

/-- Depth of `parentNode` is `v.1.1 - 1`. -/
theorem parentNode_depth {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) :
    (parentNode v hv).1.1 = v.1.1 - 1 := by
  rfl

/-- `parentNode (childNode u hu c) = u`. -/
theorem parentNode_childNode {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    parentNode (childNode u hu c) (by rw [childNode_depth]; exact Nat.succ_pos _) = u := by
  rcases u with ⟨⟨j, hj⟩, p⟩
  refine Sigma.ext (Fin.ext (by simp [parentNode, childNode])) ?_
  refine heq_of_eq ?_
  funext i
  have hi : i.1 < j := i.2
  simp [parentNode, childNode, Fin.snoc, hi]

/-- `childIndex (childNode u hu c) = c`. -/
theorem childIndex_childNode {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    childIndex (childNode u hu c) (by rw [childNode_depth]; exact Nat.succ_pos _) = c := by
  simp [childIndex, childNode, Fin.snoc]

/-- `childNode (parentNode v hv) _ (childIndex v hv) = v`. -/
theorem childNode_parentNode {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) :
    childNode (parentNode v hv) (by rw [parentNode_depth]; omega) (childIndex v hv) = v := by
  rcases v with ⟨⟨j, hj⟩, p⟩
  cases j with
  | zero => simp at hv
  | succ j =>
    refine Sigma.ext (Fin.ext (by simp [childNode, parentNode])) ?_
    refine heq_of_eq ?_
    change Fin.snoc (fun i : Fin j => p i.castSucc) (p (Fin.last j)) = p
    funext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i' => simp only [Fin.snoc_castSucc]

/-- Injectivity of `childNode` in `(u, c)`. -/
theorem childNode_injective {d k : ℕ} {u₁ u₂ : TreeNode d k}
    {hu₁ : u₁.1.1 < k} {hu₂ : u₂.1.1 < k} {c₁ c₂ : Fin d}
    (h : childNode u₁ hu₁ c₁ = childNode u₂ hu₂ c₂) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  have hpos1 : 0 < (childNode u₁ hu₁ c₁).1.1 := by rw [childNode_depth]; exact Nat.succ_pos _
  have hpos2 : 0 < (childNode u₂ hu₂ c₂).1.1 := by rw [childNode_depth]; exact Nat.succ_pos _
  have hp : u₁ = u₂ := by
    have := congrArg (fun v : {x : TreeNode d k // 0 < x.1.1} => parentNode v.1 v.2)
      (Subtype.ext h : (⟨childNode u₁ hu₁ c₁, hpos1⟩ : {x // 0 < x.1.1}) =
        ⟨childNode u₂ hu₂ c₂, hpos2⟩)
    simpa only [parentNode_childNode] using this
  subst hp
  refine ⟨rfl, ?_⟩
  have hci : childIndex (childNode u₁ hu₁ c₁) hpos1 =
      childIndex (childNode u₁ hu₁ c₂) hpos2 := by
    have := congrArg (fun v : {x : TreeNode d k // 0 < x.1.1} => childIndex v.1 v.2)
      (Subtype.ext h : (⟨childNode u₁ hu₁ c₁, hpos1⟩ : {x // 0 < x.1.1}) =
        ⟨childNode u₁ hu₁ c₂, hpos2⟩)
    exact this
  simpa [childIndex, childNode, Fin.snoc] using hci

/-- The complete `d`-ary rooted tree of depth `k` as a `SimpleGraph (TreeNode d k)`. -/
def completeTreeGraph (d k : ℕ) : SimpleGraph (TreeNode d k) where
  Adj u v :=
    (∃ (hu : u.1.1 < k) (c : Fin d), childNode u hu c = v) ∨
    (∃ (hv : v.1.1 < k) (c : Fin d), childNode v hv c = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, c, heq⟩ | ⟨hu, c, heq⟩ <;>
    · have := congrArg (fun x : TreeNode d k => x.1.1) heq
      simp [childNode] at this⟩

/-- Adjacency characterization for `completeTreeGraph d k`. -/
theorem completeTreeGraph_adj_iff {d k : ℕ} {u v : TreeNode d k} :
    (completeTreeGraph d k).Adj u v ↔
      (∃ (hu : u.1.1 < k) (c : Fin d), childNode u hu c = v) ∨
      (∃ (hv : v.1.1 < k) (c : Fin d), childNode v hv c = u) := by
  rfl

/-- Exact cardinality of `TreeNode d k`: `∑_{j=0}^k d^j`. -/
theorem card_treeNode (d k : ℕ) :
    Fintype.card (TreeNode d k) = ∑ j : Fin (k + 1), d ^ j.1 := by
  simp [TreeNode, Fintype.card_sigma, Fintype.card_fin]

/-- Size bounds for `TreeNode d k` when `d ≥ 2`: `d^k ≤ |V| ≤ 2 * d^k`. -/
theorem card_treeNode_bounds {d k : ℕ} (hd : 2 ≤ d) :
    d ^ k ≤ Fintype.card (TreeNode d k) ∧ Fintype.card (TreeNode d k) ≤ 2 * d ^ k := by
  rw [card_treeNode]
  constructor
  · exact Finset.single_le_sum (f := fun j : Fin (k + 1) => d ^ j.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨k, Nat.lt_succ_self k⟩)
  · rw [Fin.sum_univ_eq_sum_range (fun j => d ^ j)]
    have hgeom : ∀ m : ℕ, (d - 1) * ∑ j ∈ Finset.range (m + 1), d ^ j = d ^ (m + 1) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ d ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : (d - 1) * d ^ (m + 1) + d ^ (m + 1) = d ^ (m + 1 + 1) := by
          have : d = (d - 1) + 1 := by omega
          calc (d - 1) * d ^ (m + 1) + d ^ (m + 1)
              = ((d - 1) + 1) * d ^ (m + 1) := by ring
            _ = d * d ^ (m + 1) := by rw [← this]
            _ = d ^ (m + 1 + 1) := (pow_succ' d (m + 1)).symm
        omega
    have hmul := hgeom k
    have hmul_le : (d - 1) * ∑ j ∈ Finset.range (k + 1), d ^ j ≤ (d - 1) * (2 * d ^ k) := by
      have hd_le : d ^ (k + 1) ≤ (d - 1) * (2 * d ^ k) := by
        rw [pow_succ']
        have h1 : d ≤ (d - 1) * 2 := by omega
        calc d * d ^ k ≤ ((d - 1) * 2) * d ^ k := Nat.mul_le_mul_right _ h1
          _ = (d - 1) * (2 * d ^ k) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)

/-- The canonical parent edge `{parentNode v hv, v}` of a non-root node `v`. -/
def parentEdge {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) :
    (completeTreeGraph d k).edgeSet :=
  ⟨s(parentNode v hv, v), Or.inl ⟨by rw [parentNode_depth]; omega, childIndex v hv,
    childNode_parentNode v hv⟩⟩

/-- Underlying unordered pair of `parentEdge v hv`. -/
theorem parentEdge_val {d k : ℕ} (v : TreeNode d k) (hv : 0 < v.1.1) :
    (parentEdge v hv).1 = s(parentNode v hv, v) := by
  rfl

/-- Canonical child edge `{u, childNode u hu c}` of a non-leaf node `u`. -/
def childEdge {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    (completeTreeGraph d k).edgeSet :=
  ⟨s(u, childNode u hu c), Or.inl ⟨hu, c, rfl⟩⟩

/-- Underlying unordered pair of `childEdge u hu c`. -/
theorem childEdge_val {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) (c : Fin d) :
    (childEdge u hu c).1 = s(u, childNode u hu c) := by
  rfl

/-- Every edge of `completeTreeGraph d k` corresponds uniquely to a non-root node via
`parentEdge`. -/
noncomputable def edgeEquivNonRoot (d k : ℕ) :
    {v : TreeNode d k // 0 < v.1.1} ≃ (completeTreeGraph d k).edgeSet :=
  Equiv.ofBijective (fun v => parentEdge v.1 v.2) <| by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hsym : s(parentNode v₁ hv₁, v₁) = s(parentNode v₂ hv₂, v₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · exact Subtype.ext rfl
      · exfalso
        have hd1 := congrArg (fun x : TreeNode d k => x.1.1) h1
        have hd2 := congrArg (fun x : TreeNode d k => x.1.1) h2
        simp [parentNode] at hd1 hd2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨hu, c, h⟩ | ⟨hv, c, h⟩
        · dsimp only at h
          refine ⟨⟨childNode u hu c, by rw [childNode_depth]; exact Nat.succ_pos _⟩, Subtype.ext ?_⟩
          simp only [parentEdge]
          rw [parentNode_childNode, h]
        · dsimp only at h
          refine ⟨⟨childNode v hv c, by rw [childNode_depth]; exact Nat.succ_pos _⟩, Subtype.ext ?_⟩
          simp only [parentEdge]
          rw [parentNode_childNode, h, Sym2.eq_swap]

/-- `completeTreeGraph d k` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_completeTreeGraph (d k : ℕ) : (completeTreeGraph d k).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach_root : ∀ v : TreeNode d k, (completeTreeGraph d k).Reachable v (rootNode d k) := by
    intro v
    have haux : ∀ j (v : TreeNode d k), v.1.1 = j →
        (completeTreeGraph d k).Reachable v (rootNode d k) := by
      intro j
      induction j with
      | zero =>
        intro ⟨⟨j, hj⟩, p⟩ h0
        simp only at h0
        subst h0
        have heq : (⟨⟨0, hj⟩, p⟩ : TreeNode d k) = rootNode d k := by
          refine Sigma.ext (Fin.ext rfl) ?_
          refine heq_of_eq ?_
          funext i
          exact Fin.elim0 i
        rw [heq]
      | succ j ih =>
        intro v hj
        have hv : 0 < v.1.1 := by omega
        have hadj : (completeTreeGraph d k).Adj v (parentNode v hv) :=
          Or.inr ⟨by rw [parentNode_depth]; omega, childIndex v hv, childNode_parentNode v hv⟩
        exact hadj.reachable.trans (ih (parentNode v hv) (by rw [parentNode_depth]; omega))
    exact haux v.1.1 v rfl
  constructor
  · exact
      { preconnected := fun u v => (hreach_root u).trans (hreach_root v).symm
        nonempty := ⟨rootNode d k⟩ }
  · have hcard_e : Nat.card (completeTreeGraph d k).edgeSet =
        Fintype.card {v : TreeNode d k // 0 < v.1.1} := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (edgeEquivNonRoot d k)).symm
    rw [hcard_e, Nat.card_eq_fintype_card]
    have hcompl := Fintype.card_subtype_compl (fun v : TreeNode d k => 0 < v.1.1)
    have hle := Fintype.card_subtype_le (fun v : TreeNode d k => 0 < v.1.1)
    have hroot_card : Fintype.card {v : TreeNode d k // ¬ 0 < v.1.1} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨rootNode d k, by simp [rootNode]⟩, fun ⟨⟨⟨j, hj⟩, p⟩, hnot⟩ => ?_⟩
      dsimp only at hnot
      have hj0 : j = 0 := by omega
      subst hj0
      refine Subtype.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq ?_))
      funext i
      exact Fin.elim0 i
    omega

/-- `completeTreeGraph d k` augmented with `pad` extra leaves attached directly to the root, so
its vertex count is `Fintype.card (TreeNode d k) + pad`. -/
def paddedCompleteTree (d k pad : ℕ) : SimpleGraph (TreeNode d k ⊕ Fin pad) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => (completeTreeGraph d k).Adj x y
    | Sum.inl x, Sum.inr _ => x = rootNode d k
    | Sum.inr _, Sum.inl y => y = rootNode d k
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact (completeTreeGraph d k).symm.symm _ _ h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl x => exact (completeTreeGraph d k).loopless.irrefl x h
    | inr _ => exact h⟩

/-- `paddedCompleteTree d k pad` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_paddedCompleteTree (d k pad : ℕ) : (paddedCompleteTree d k pad).IsTree := by
  classical
  have hT := isTree_completeTreeGraph d k
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach_root : ∀ v : TreeNode d k ⊕ Fin pad,
      (paddedCompleteTree d k pad).Reachable v (Sum.inl (rootNode d k)) := by
    rintro (x | i)
    · have hrx : (completeTreeGraph d k).Reachable x (rootNode d k) := hT.connected x (rootNode d k)
      obtain ⟨w⟩ := hrx
      exact ⟨w.map (⟨Sum.inl, fun h => h⟩ : completeTreeGraph d k →g paddedCompleteTree d k pad)⟩
    · exact SimpleGraph.Adj.reachable (show (paddedCompleteTree d k pad).Adj (Sum.inr i)
        (Sum.inl (rootNode d k)) from rfl)
  constructor
  · exact
      { preconnected := fun u v => (hreach_root u).trans (hreach_root v).symm
        nonempty := ⟨Sum.inl (rootNode d k)⟩ }
  · let eEquiv : (completeTreeGraph d k).edgeSet ⊕ Fin pad ≃
        (paddedCompleteTree d k pad).edgeSet :=
      Equiv.ofBijective
        (Sum.elim
          (fun e => ⟨Sym2.map Sum.inl e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ x y => exact he⟩)
          (fun i => ⟨s(Sum.inl (rootNode d k), Sum.inr i), rfl⟩))
        ⟨(by
          rintro (⟨e₁, he₁⟩ | i₁) (⟨e₂, he₂⟩ | i₂) hEq
          · have hsym : Sym2.map Sum.inl e₁ = Sym2.map Sum.inl e₂ := congrArg Subtype.val hEq
            exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective Sum.inl_injective hsym))
          · exfalso
            have hsym : Sym2.map Sum.inl e₁ = s(Sum.inl (rootNode d k), Sum.inr i₂) :=
              congrArg Subtype.val hEq
            have hmem : Sum.inr i₂ ∈ Sym2.map Sum.inl e₁ := by
              rw [hsym]; exact Sym2.mem_mk_right _ _
            rw [Sym2.mem_map] at hmem
            rcases hmem with ⟨_, _, h⟩; cases h
          · exfalso
            have hsym : s(Sum.inl (rootNode d k), Sum.inr i₁) = Sym2.map Sum.inl e₂ :=
              congrArg Subtype.val hEq
            have hmem : Sum.inr i₁ ∈ Sym2.map Sum.inl e₂ := by
              rw [← hsym]; exact Sym2.mem_mk_right _ _
            rw [Sym2.mem_map] at hmem
            rcases hmem with ⟨_, _, h⟩; cases h
          · have hsym : s(Sum.inl (rootNode d k), Sum.inr i₁) =
                s(Sum.inl (rootNode d k), Sum.inr i₂) := congrArg Subtype.val hEq
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
            · exact congrArg Sum.inr (Sum.inr.inj h)
            · exact nomatch h),
         (by
          rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            cases u with
            | inl x =>
              cases v with
              | inl y => exact ⟨Sum.inl ⟨s(x, y), he⟩, rfl⟩
              | inr j =>
                dsimp only [paddedCompleteTree, SimpleGraph.mem_edgeSet] at he
                subst he
                exact ⟨Sum.inr j, rfl⟩
            | inr i =>
              cases v with
              | inl y =>
                dsimp only [paddedCompleteTree, SimpleGraph.mem_edgeSet] at he
                subst he
                exact ⟨Sum.inr i, Subtype.ext Sym2.eq_swap⟩
              | inr _ => exact False.elim he)⟩
    have hcard_e : Nat.card (paddedCompleteTree d k pad).edgeSet =
        Nat.card (completeTreeGraph d k).edgeSet + pad := by
      rw [← Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
        Nat.card_eq_fintype_card]
    have hcard_v : Nat.card (TreeNode d k ⊕ Fin pad) = Nat.card (TreeNode d k) + pad := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card]
    have htree_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    omega

/-- Embedding an edge of `completeTreeGraph d k` into `paddedCompleteTree d k pad`. -/
theorem paddedCompleteTree_adj_inl {d k pad : ℕ} {x y : TreeNode d k}
    (h : (completeTreeGraph d k).Adj x y) :
    (paddedCompleteTree d k pad).Adj (Sum.inl x) (Sum.inl y) :=
  h

/-! ### Greedy online graph balancing and pointwise monotonicity (`main.tex:376, 445`) -/

section GreedyAlg

variable {V : Type*} [LinearOrder V]

/-- Canonical ordered endpoints `(min u v, max u v)` of an unordered edge, so tie-breaking coin
`c s(u, v)` is completely symmetric in `u` and `v`. -/
def greedyTarget (load : V → ℕ) (c : Sym2 V → Bool) (u v : V) : V :=
  let a := min u v
  let b := max u v
  if load a < load b then a
  else if load b < load a then b
  else if c s(u, v) then a else b

/-- Unfolding equation for `greedyTarget`. -/
theorem greedyTarget_eq (load : V → ℕ) (c : Sym2 V → Bool) (u v : V) :
    greedyTarget load c u v =
      if load (min u v) < load (max u v) then min u v
      else if load (max u v) < load (min u v) then max u v
      else if c s(u, v) then min u v else max u v := by
  rfl

/-- `greedyTarget` on `(min u v, max u v)` equals `greedyTarget` on `(u, v)`. -/
theorem greedyTarget_min_max (load : V → ℕ) (c : Sym2 V → Bool) (u v : V) :
    greedyTarget load c (min u v) (max u v) = greedyTarget load c u v := by
  have hmin : min (min u v) (max u v) = min u v := min_eq_left min_le_max
  have hmax : max (min u v) (max u v) = max u v := max_eq_right min_le_max
  have hs : s(min u v, max u v) = s(u, v) := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]
  simp only [greedyTarget, hmin, hmax, hs]

/-- `greedyTarget` is symmetric in `u` and `v`. -/
theorem greedyTarget_symm (load : V → ℕ) (c : Sym2 V → Bool) (u v : V) :
    greedyTarget load c u v = greedyTarget load c v u := by
  simp only [greedyTarget, min_comm u v, max_comm u v, Sym2.eq_swap]

/-- `greedyTarget` always returns one of `u` or `v`. -/
theorem greedyTarget_mem (load : V → ℕ) (c : Sym2 V → Bool) (u v : V) :
    greedyTarget load c u v ∈ s(u, v) := by
  unfold greedyTarget
  have hmin : min u v ∈ s(u, v) := by
    rcases le_total u v with h | h
    · rw [min_eq_left h]; exact Sym2.mem_mk_left u v
    · rw [min_eq_right h]; exact Sym2.mem_mk_right u v
  have hmax : max u v ∈ s(u, v) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; exact Sym2.mem_mk_right u v
    · rw [max_eq_left h]; exact Sym2.mem_mk_left u v
  dsimp only
  split_ifs <;> assumption

/-- Single greedy step updating the vertex load vector upon arrival of edge `(u, v)`. -/
def greedyStep (load : V → ℕ) (c : Sym2 V → Bool) (e : V × V) : V → ℕ :=
  let w := greedyTarget load c e.1 e.2
  Function.update load w (load w + 1)

/-- Load vector produced by running `Greedy` from initial load `load` over edge list `S`. -/
def greedyLoadFrom (load : V → ℕ) (S : List (V × V)) (c : Sym2 V → Bool) : V → ℕ :=
  S.foldl (fun l e => greedyStep l c e) load

/-- Load vector produced by running `Greedy` from zero initial load over edge list `S`. -/
def greedyLoadList (S : List (V × V)) (c : Sym2 V → Bool) : V → ℕ :=
  greedyLoadFrom (fun _ => 0) S c

/-- Unfolding equation for `greedyStep`. -/
theorem greedyStep_eq (load : V → ℕ) (c : Sym2 V → Bool) (e : V × V) :
    greedyStep load c e =
      Function.update load (greedyTarget load c e.1 e.2)
        (load (greedyTarget load c e.1 e.2) + 1) := by
  rfl

/-- `greedyLoadFrom` on the empty list returns the initial load. -/
theorem greedyLoadFrom_nil (load : V → ℕ) (c : Sym2 V → Bool) :
    greedyLoadFrom load [] c = load := by
  rfl

/-- `greedyLoadFrom` on `e :: S` performs one `greedyStep` then processes `S`. -/
theorem greedyLoadFrom_cons (load : V → ℕ) (e : V × V) (S : List (V × V)) (c : Sym2 V → Bool) :
    greedyLoadFrom load (e :: S) c = greedyLoadFrom (greedyStep load c e) S c := by
  rfl

/-- `greedyLoadList` starts from the all-zero load vector. -/
theorem greedyLoadList_eq (S : List (V × V)) (c : Sym2 V → Bool) :
    greedyLoadList S c = greedyLoadFrom (fun _ => 0) S c := by
  rfl

/-- `greedyLoadList` on the empty list is zero. -/
theorem greedyLoadList_nil (c : Sym2 V → Bool) (v : V) :
    greedyLoadList [] c v = 0 := by
  rfl

/-- One step of `greedyStep` never decreases any vertex's load. -/
theorem le_greedyStep (load : V → ℕ) (c : Sym2 V → Bool) (e : V × V) (v : V) :
    load v ≤ greedyStep load c e v := by
  unfold greedyStep
  by_cases h : v = greedyTarget load c e.1 e.2
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- One step of `greedyStep` is monotone in the load vector under identical coin flips! -/
theorem greedyStep_mono {l₁ l₂ : V → ℕ} (hle : ∀ v, l₁ v ≤ l₂ v)
    (c : Sym2 V → Bool) (e : V × V) (v : V) :
    greedyStep l₁ c e v ≤ greedyStep l₂ c e v := by
  set a := min e.1 e.2
  set b := max e.1 e.2
  set w₁ := greedyTarget l₁ c e.1 e.2
  set w₂ := greedyTarget l₂ c e.1 e.2
  have hw1_def : w₁ = if l₁ a < l₁ b then a else if l₁ b < l₁ a then b
      else if c s(e.1, e.2) then a else b := rfl
  have hw2_def : w₂ = if l₂ a < l₂ b then a else if l₂ b < l₂ a then b
      else if c s(e.1, e.2) then a else b := rfl
  have ha : l₁ a ≤ l₂ a := hle a
  have hb : l₁ b ≤ l₂ b := hle b
  have hcase : ∀ x : V,
      Function.update l₁ w₁ (l₁ w₁ + 1) x ≤ Function.update l₂ w₂ (l₂ w₂ + 1) x := by
    intro x
    by_cases hxw₁ : x = w₁
    · subst hxw₁
      rw [Function.update_self]
      by_cases hxw₂ : w₁ = w₂
      · rw [← hxw₂, Function.update_self]; exact Nat.add_le_add_right (hle w₁) 1
      · rw [Function.update_of_ne hxw₂]
        have hw1_ab : w₁ = a ∨ w₁ = b := by
          rw [hw1_def]; split_ifs <;> simp
        have hw2_ab : w₂ = a ∨ w₂ = b := by
          rw [hw2_def]; split_ifs <;> simp
        rcases hw1_ab with h1a | h1b <;> rcases hw2_ab with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) hxw₂
        · have h1le : l₁ a ≤ l₁ b := by
            by_contra hgt
            push Not at hgt
            have hnot : ¬ l₁ a < l₁ b := by omega
            have hw1b : w₁ = b := by rw [hw1_def, ite_eq_right hnot, ite_eq_left hgt]
            exact hxw₂ (hw1b.trans h2b.symm)
          have h2le : l₂ b ≤ l₂ a := by
            by_contra hgt
            push Not at hgt
            have hw2a : w₂ = a := by rw [hw2_def, ite_eq_left hgt]
            exact hxw₂ (h1a.trans hw2a.symm)
          by_cases heq1 : l₁ a = l₁ b
          · by_cases heq2 : l₂ a = l₂ b
            · exfalso
              have hw1c : w₁ = if c s(e.1, e.2) then a else b := by
                rw [hw1_def, ite_eq_right (by omega), ite_eq_right (by omega)]
              have hw2c : w₂ = if c s(e.1, e.2) then a else b := by
                rw [hw2_def, ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hxw₂ (hw1c.trans hw2c.symm)
            · rw [h1a]; omega
          · rw [h1a]; omega
        · have h1le : l₁ b ≤ l₁ a := by
            by_contra hgt
            push Not at hgt
            have hw1a : w₁ = a := by rw [hw1_def, ite_eq_left hgt]
            exact hxw₂ (hw1a.trans h2a.symm)
          have h2le : l₂ a ≤ l₂ b := by
            by_contra hgt
            push Not at hgt
            have hnot : ¬ l₂ a < l₂ b := by omega
            have hw2b : w₂ = b := by rw [hw2_def, ite_eq_right hnot, ite_eq_left hgt]
            exact hxw₂ (h1b.trans hw2b.symm)
          by_cases heq1 : l₁ a = l₁ b
          · by_cases heq2 : l₂ a = l₂ b
            · exfalso
              have hw1c : w₁ = if c s(e.1, e.2) then a else b := by
                rw [hw1_def, ite_eq_right (by omega), ite_eq_right (by omega)]
              have hw2c : w₂ = if c s(e.1, e.2) then a else b := by
                rw [hw2_def, ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hxw₂ (hw1c.trans hw2c.symm)
            · rw [h1b]; omega
          · rw [h1b]; omega
        · exact absurd (h1b.trans h2b.symm) hxw₂
    · rw [Function.update_of_ne hxw₁]
      by_cases hxw₂ : x = w₂
      · subst hxw₂; rw [Function.update_self]; exact (hle w₂).trans (Nat.le_succ _)
      · rw [Function.update_of_ne hxw₂]; exact hle x
  exact hcase v

/-- **Pointwise Monotonicity of Greedy** (`main.tex:445`):
if `l₁ ≤ l₂` pointwise and `S₁` is a sublist of `S₂`, then under the same tie-breaking coins `c`,
`greedyLoadFrom l₁ S₁ c v ≤ greedyLoadFrom l₂ S₂ c v` for every vertex `v`. -/
theorem greedyLoadFrom_mono_sublist {S₁ S₂ : List (V × V)} (hsub : List.Sublist S₁ S₂)
    {l₁ l₂ : V → ℕ} (hle : ∀ v, l₁ v ≤ l₂ v) (c : Sym2 V → Bool) (v : V) :
    greedyLoadFrom l₁ S₁ c v ≤ greedyLoadFrom l₂ S₂ c v := by
  induction hsub generalizing l₁ l₂ with
  | slnil => exact hle v
  | cons e _ ih =>
    exact ih (fun x => (hle x).trans (le_greedyStep l₂ c e x))
  | cons_cons e _ ih =>
    exact ih (fun x => greedyStep_mono hle c e x)

/-- Inserting extra edges into an arrival sequence can only increase every vertex's load under
`Greedy` (`main.tex:445`). -/
theorem greedyLoadList_mono_sublist {S₁ S₂ : List (V × V)} (hsub : List.Sublist S₁ S₂)
    (c : Sym2 V → Bool) (v : V) :
    greedyLoadList S₁ c v ≤ greedyLoadList S₂ c v :=
  greedyLoadFrom_mono_sublist hsub (fun _ => le_rfl) c v

/-- Append property of `greedyLoadFrom`. -/
theorem greedyLoadFrom_append (load : V → ℕ) (S₁ S₂ : List (V × V)) (c : Sym2 V → Bool) :
    greedyLoadFrom load (S₁ ++ S₂) c = greedyLoadFrom (greedyLoadFrom load S₁ c) S₂ c :=
  List.foldl_append

/-- Processing edges disjoint from `u` leaves `u`'s load unchanged. -/
theorem greedyLoadFrom_eq_of_not_mem (load : V → ℕ) (S : List (V × V)) (c : Sym2 V → Bool)
    {u : V} (hnot : ∀ e ∈ S, e.1 ≠ u ∧ e.2 ≠ u) :
    greedyLoadFrom load S c u = load u := by
  induction S generalizing load with
  | nil => rfl
  | cons e S ih =>
    have he := hnot e (List.mem_cons_self)
    have hne : u ≠ greedyTarget load c e.1 e.2 := by
      intro heq
      have hmem := greedyTarget_mem load c e.1 e.2
      rw [← heq, Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact he.1 rfl
      · exact he.2 rfl
    have hstep : greedyStep load c e u = load u := by
      simp [greedyStep, Function.update_of_ne hne]
    rw [greedyLoadFrom, List.foldl_cons, ← greedyLoadFrom,
      ih (greedyStep load c e) (fun e' he' => hnot e' (List.mem_cons_of_mem e he')), hstep]

end GreedyAlg

/-! ### Exact coupling between bucket arrival times and uniform permutations (`main.tex:393-394`) -/

section BucketCoupling

variable {E : Type*} {m k : ℕ}

/-- Given an edge indexing `eEquiv : Fin m ≃ E`, a bucket vector `b : E → Fin k`, and a
tie-breaking permutation `τ : Equiv.Perm E`, the induced strict key
`e ↦ toLex (b e, eEquiv.symm (τ e))` is injective on `E`. -/
def lexKey (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ : Equiv.Perm E) (e : E) :
    Fin k ×ₗ Fin m :=
  toLex (b e, eEquiv.symm (τ e))

/-- `lexKey eEquiv b τ` is injective on `E`. -/
theorem lexKey_injective (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ : Equiv.Perm E) :
    Function.Injective (lexKey eEquiv b τ) := by
  intro e₁ e₂ h
  have h2 : eEquiv.symm (τ e₁) = eEquiv.symm (τ e₂) := congrArg (fun p => (ofLex p).2) h
  exact τ.injective (eEquiv.symm.injective h2)

variable [Fintype E]

/-- The arrival order `lexPerm eEquiv b τ : Fin m ≃ E` obtained by sorting edges `E` in strictly
increasing order of `lexKey eEquiv b τ`. -/
noncomputable def lexPerm (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ : Equiv.Perm E) :
    Fin m ≃ E :=
  let img := Finset.univ.image (lexKey eEquiv b τ)
  have hcard : img.card = m := by
    rw [Finset.card_image_of_injective _ (lexKey_injective eEquiv b τ), Finset.card_univ,
      ← Fintype.card_congr eEquiv, Fintype.card_fin]
  let ordIso : Fin m ≃o img := img.orderIsoOfFin hcard
  let toImg : E ≃ img :=
    Equiv.ofBijective
      (fun e => ⟨lexKey eEquiv b τ e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩)
      ⟨fun _ _ h => lexKey_injective eEquiv b τ (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
         exact ⟨e, rfl⟩⟩
  ordIso.toEquiv.trans toImg.symm

/-- `lexPerm` is strictly increasing with respect to `lexKey`. -/
theorem lexKey_lexPerm_strictMono (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ : Equiv.Perm E) :
    StrictMono (fun i : Fin m => lexKey eEquiv b τ (lexPerm eEquiv b τ i)) := by
  intro i j hij
  unfold lexPerm
  dsimp only [Equiv.trans_apply, OrderIso.toEquiv_symm]
  set img := Finset.univ.image (lexKey eEquiv b τ)
  have hcard : img.card = m := by
    rw [Finset.card_image_of_injective _ (lexKey_injective eEquiv b τ), Finset.card_univ,
      ← Fintype.card_congr eEquiv, Fintype.card_fin]
  set ordIso : Fin m ≃o img := img.orderIsoOfFin hcard
  set toImg : E ≃ img :=
    Equiv.ofBijective
      (fun e => ⟨lexKey eEquiv b τ e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩)
      ⟨fun _ _ h => lexKey_injective eEquiv b τ (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
         exact ⟨e, rfl⟩⟩
  have hval : ∀ x : img, lexKey eEquiv b τ (toImg.symm x) = x.1 := by
    intro x
    have := toImg.apply_symm_apply x
    exact congrArg Subtype.val this
  change lexKey eEquiv b τ (toImg.symm (ordIso i)) < lexKey eEquiv b τ (toImg.symm (ordIso j))
  rw [hval, hval]
  exact ordIso.strictMono hij

/-- If `b e₁ < b e₂`, then `e₁` arrives strictly before `e₂` in `lexPerm eEquiv b τ`. -/
theorem lexPerm_symm_lt_of_bucket_lt (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ : Equiv.Perm E)
    {e₁ e₂ : E} (hlt : b e₁ < b e₂) :
    (lexPerm eEquiv b τ).symm e₁ < (lexPerm eEquiv b τ).symm e₂ := by
  have hkey : lexKey eEquiv b τ e₁ < lexKey eEquiv b τ e₂ := Prod.Lex.left _ _ hlt
  have hsm := lexKey_lexPerm_strictMono eEquiv b τ
  by_contra hge
  push Not at hge
  have hle : lexKey eEquiv b τ e₂ ≤ lexKey eEquiv b τ e₁ := by
    have := hsm.monotone hge
    simpa only [Equiv.apply_symm_apply] using this
  exact not_lt.mpr hle hkey

/-- Equivariance of `lexPerm` under right composition with a permutation `ρ : Equiv.Perm E`:
`lexPerm eEquiv (b ∘ ρ) (τ * ρ) = (lexPerm eEquiv b τ).trans ρ.symm`. -/
theorem lexPerm_comp_perm (eEquiv : Fin m ≃ E) (b : E → Fin k) (τ ρ : Equiv.Perm E) :
    lexPerm eEquiv (b ∘ ρ) (τ * ρ) = (lexPerm eEquiv b τ).trans ρ.symm := by
  -- Both sides are bijections `Fin m ≃ E` whose composition with `lexKey eEquiv (b ∘ ρ) (τ * ρ)`
  -- is strictly increasing; two strictly increasing maps `Fin m → α` with the same image coincide!
  have hkey_eq : ∀ e : E, lexKey eEquiv (b ∘ ρ) (τ * ρ) e = lexKey eEquiv b τ (ρ e) := by
    intro e; rfl
  have hsm1 : StrictMono (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
      (lexPerm eEquiv (b ∘ ρ) (τ * ρ) i)) :=
    lexKey_lexPerm_strictMono eEquiv (b ∘ ρ) (τ * ρ)
  have hsm2 : StrictMono (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
      (((lexPerm eEquiv b τ).trans ρ.symm) i)) := by
    intro i j hij
    simp only [Equiv.trans_apply, hkey_eq, Equiv.apply_symm_apply]
    exact lexKey_lexPerm_strictMono eEquiv b τ hij
  have hrange : Set.range (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
        (lexPerm eEquiv (b ∘ ρ) (τ * ρ) i)) =
      Set.range (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
        (((lexPerm eEquiv b τ).trans ρ.symm) i)) := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(lexPerm eEquiv b τ).symm (ρ (lexPerm eEquiv (b ∘ ρ) (τ * ρ) i)), by
        simp [Equiv.trans_apply, hkey_eq]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(lexPerm eEquiv (b ∘ ρ) (τ * ρ)).symm (((lexPerm eEquiv b τ).trans ρ.symm) i), by
        simp⟩
  have hfun_eq : (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
        (lexPerm eEquiv (b ∘ ρ) (τ * ρ) i)) =
      (fun i : Fin m => lexKey eEquiv (b ∘ ρ) (τ * ρ)
        (((lexPerm eEquiv b τ).trans ρ.symm) i)) :=
    StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2 |>.mp hrange
  ext i
  exact lexKey_injective eEquiv (b ∘ ρ) (τ * ρ) (congrFun hfun_eq i)

variable [DecidableEq E]

/-- **Exact Uniform Coupling**: every edge arrival ordering `π : Fin m ≃ E` has the exact same
fiber cardinality `k ^ m` (i.e. `Fintype.card (E → Fin k)`) under `lexPerm eEquiv`. -/
theorem lexPerm_fiber_card (eEquiv : Fin m ≃ E) (π : Fin m ≃ E) :
    (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
      lexPerm eEquiv p.1 p.2 = π).card = Fintype.card (E → Fin k) := by
  classical
  have hconst : ∀ π₁ π₂ : Fin m ≃ E,
      (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
        lexPerm eEquiv p.1 p.2 = π₁).card =
      (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
        lexPerm eEquiv p.1 p.2 = π₂).card := by
    intro π₁ π₂
    let ρ : Equiv.Perm E := π₂.symm.trans π₁
    refine Finset.card_bij (fun p _ => (p.1 ∘ ρ, p.2 * ρ)) ?_ ?_ ?_
    · intro ⟨b, τ⟩ hp
      have h1 : lexPerm eEquiv b τ = π₁ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [lexPerm_comp_perm, h1]
      ext i
      simp [ρ]
    · intro ⟨b₁, τ₁⟩ _ ⟨b₂, τ₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      refine Prod.ext ?_ (mul_right_cancel heq.2)
      funext e
      have := congrFun heq.1 (ρ.symm e)
      simpa using this
    · intro ⟨b', τ'⟩ hp'
      have h2 : lexPerm eEquiv b' τ' = π₂ := (Finset.mem_filter.mp hp').2
      refine ⟨(b' ∘ ρ.symm, τ' * ρ.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [lexPerm_comp_perm, h2]
        ext i
        simp [ρ]
      · ext x
        · simp
        · simp [mul_assoc]
  have hsum : ∑ π' : Fin m ≃ E,
      (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
        lexPerm eEquiv p.1 p.2 = π').card =
      Fintype.card (E → Fin k) * Fintype.card (Equiv.Perm E) := by
    rw [← Finset.card_biUnion (fun π₁ _ π₂ _ hne => Finset.disjoint_filter.mpr
      fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    have hunion : Finset.univ.biUnion (fun π' : Fin m ≃ E =>
        Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E => lexPerm eEquiv p.1 p.2 = π') =
        Finset.univ := by
      ext p
      simp
    rw [hunion, Finset.card_univ, Fintype.card_prod]
  have hsum2 : ∑ π' : Fin m ≃ E,
      (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
        lexPerm eEquiv p.1 p.2 = π').card =
      Fintype.card (Fin m ≃ E) *
        (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
          lexPerm eEquiv p.1 p.2 = π).card := by
    calc _ = ∑ _π' : Fin m ≃ E,
            (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
              lexPerm eEquiv p.1 p.2 = π).card :=
          Finset.sum_congr rfl fun π' _ => hconst π' π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_eq : Fintype.card (Fin m ≃ E) = Fintype.card (Equiv.Perm E) :=
    Fintype.card_congr (Equiv.equivCongr eEquiv (Equiv.refl E))
  have hpos : 0 < Fintype.card (Equiv.Perm E) := Fintype.card_pos
  rw [hsum2, hcard_eq, mul_comm (Fintype.card (E → Fin k))] at hsum
  exact Nat.eq_of_mul_eq_mul_left hpos hsum

/-- Pushforward counting identity: the fraction of arrival orders `π : Fin m ≃ E` satisfying `P`
equals the fraction of pairs `(b, τ) : (E → Fin k) × Equiv.Perm E` satisfying
`P (lexPerm eEquiv b τ)`. -/
theorem card_filter_lexPerm (eEquiv : Fin m ≃ E) (P : (Fin m ≃ E) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E => P (lexPerm eEquiv p.1 p.2)).card =
      Fintype.card (E → Fin k) * (Finset.univ.filter P).card := by
  classical
  have hbi : (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
        P (lexPerm eEquiv p.1 p.2)) =
      (Finset.univ.filter P).biUnion (fun π =>
        Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E => lexPerm eEquiv p.1 p.2 = π) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hp; exact ⟨lexPerm eEquiv p.1 p.2, hp, rfl⟩
    · rintro ⟨π, hπ, rfl⟩; exact hπ
  rw [hbi, Finset.card_biUnion (fun π₁ _ π₂ _ hne => Finset.disjoint_filter.mpr
    fun _ _ h1 h2 => hne (h1.symm.trans h2))]
  calc ∑ π ∈ Finset.univ.filter P,
        (Finset.univ.filter fun p : (E → Fin k) × Equiv.Perm E =>
          lexPerm eEquiv p.1 p.2 = π).card
      = ∑ _π ∈ Finset.univ.filter P, Fintype.card (E → Fin k) :=
        Finset.sum_congr rfl fun π _ => lexPerm_fiber_card eEquiv π
    _ = Fintype.card (E → Fin k) * (Finset.univ.filter P).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

end BucketCoupling

end Papers.arxiv_2405_07949
