module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15983.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Indexed Representation of HC Trees and Pointer-Based Interchanges

Node-indexed representation of hierarchical clustering trees on `m = 2n - 1` nodes for Section 5
of Hossein Jowhari, *Hierarchical Clustering via Local Search* (`arXiv:2405.15983`,
`main.tex:843-857`).

## Main definitions

- `IndexedTree`: array-friendly tree on `Fin (2 * n - 1)` storing `root`, `kind`, `parent`, and
  `subSize`.
- `IndexedTree.subtree`, `IndexedTree.nodeHeight`: decoded `UnorderedBTree (Fin n)` and node
  height for each node identifier.
- `IndexedTree.ValidTree`: structural well-formedness invariant linking `IndexedTree n` to an
  `HCTree n`.
- `InterchangeMove`, `moveEndpoints`, `IsValidMove`, `applyMoveTree`: concrete interchange move
  at an internal edge `(x, y)` and `O(1)` pointer update.

## Main results

- `IndexedTree.exists_indexedTree`: every `T : HCTree n` admits a valid `IndexedTree n`.
- `applyMoveTree_valid`: applying a valid `InterchangeMove` preserves `ValidTree`, realizes an
  `HCInterchange`, updates revenue by `|z| w(stay, z') - |z'| w(stay, z)`, and leaves the leaf
  set of every node `u ≠ mv.nodeX` unchanged.
-/

public section

namespace Papers.arxiv_2405_15983

/-- Representation of an HC tree of order `n` whose `m = 2n - 1` nodes have unique identifiers
in `Fin (2 * n - 1)` (`main.tex:843-845`). -/
structure IndexedTree (n : ℕ) where
  /-- Root node identifier. -/
  root : Fin (2 * n - 1)
  /-- Node classification: leaf label in `Fin n` or internal node children `(left, right)`. -/
  kind : Fin (2 * n - 1) → Fin n ⊕ (Fin (2 * n - 1) × Fin (2 * n - 1))
  /-- Parent pointer (`none` iff the node is `root`). -/
  parent : Fin (2 * n - 1) → Option (Fin (2 * n - 1))
  /-- Number of leaves in the subtree rooted at each node. -/
  subSize : Fin (2 * n - 1) → ℕ

namespace IndexedTree

variable {n : ℕ}

/-- Fuel-bounded recursive decoding of the subtree rooted at node `u`. -/
def subtreeAux : ℕ → IndexedTree n → Fin (2 * n - 1) → UnorderedBTree (Fin n)
  | 0, it, u =>
    match it.kind u with
    | .inl a => .leaf a
    | .inr _ => .leaf ⟨0, by have := u.2; omega⟩
  | fuel + 1, it, u =>
    match it.kind u with
    | .inl a => .leaf a
    | .inr (l, r) => .node (subtreeAux fuel it l) (subtreeAux fuel it r)

/-- Unordered full binary subtree `T_u` rooted at node `u`. -/
def subtree (it : IndexedTree n) (u : Fin (2 * n - 1)) : UnorderedBTree (Fin n) :=
  subtreeAux (it.subSize u) it u

/-- Fuel-bounded recursive computation of the height of node `u` (`0` for leaves). -/
def nodeHeightAux : ℕ → IndexedTree n → Fin (2 * n - 1) → ℕ
  | 0, _, _ => 0
  | fuel + 1, it, u =>
    match it.kind u with
    | .inl _ => 0
    | .inr (l, r) => 1 + max (nodeHeightAux fuel it l) (nodeHeightAux fuel it r)

/-- Height of node `u` in `it` (`0` for leaves, `1 + max (height l) (height r)` for internal
nodes; `main.tex:848`). -/
def nodeHeight (it : IndexedTree n) (u : Fin (2 * n - 1)) : ℕ :=
  nodeHeightAux (it.subSize u) it u

/-- Structural validity invariant asserting that `it` faithfully represents `T : HCTree n`. -/
structure ValidTree (it : IndexedTree n) (T : HCTree n) : Prop where
  /-- Only the root has no parent. -/
  parent_none_iff : ∀ u, it.parent u = none ↔ u = it.root
  /-- Every subtree has at least one leaf. -/
  subSize_pos : ∀ u, 0 < it.subSize u
  /-- Every leaf has subtree size `1`. -/
  kind_leaf : ∀ u a, it.kind u = .inl a → it.subSize u = 1
  /-- Every internal node has two distinct children whose parents point back to it and whose
  subtree sizes sum to its subtree size. -/
  kind_node : ∀ u l r, it.kind u = .inr (l, r) →
    it.subSize u = it.subSize l + it.subSize r ∧ l ≠ r ∧
      it.parent l = some u ∧ it.parent r = some u
  /-- Every parent pointer matches an actual child slot of the parent node. -/
  parent_some : ∀ v u, it.parent v = some u →
    ∃ l r, it.kind u = .inr (l, r) ∧ (v = l ∨ v = r)
  /-- The tree decoded at `root` equals `T`. -/
  subtree_root : it.subtree it.root = T.toUnorderedBTree

/-- Fuel independence of `subtreeAux` given only the local size invariants. -/
private theorem subtreeAux_eq_of_size {it : IndexedTree n}
    (hpos : ∀ u, 0 < it.subSize u)
    (hleaf : ∀ u a, it.kind u = .inl a → it.subSize u = 1)
    (hnode : ∀ u l r, it.kind u = .inr (l, r) → it.subSize u = it.subSize l + it.subSize r) :
    ∀ k : ℕ, ∀ u : Fin (2 * n - 1), it.subSize u ≤ k →
      subtreeAux k it u = it.subtree u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hle
    have hupos := hpos u
    cases k with
    | zero => omega
    | succ k =>
      cases hk : it.kind u with
      | inl a =>
        have hs := hleaf u a hk
        simp only [subtree, hs, subtreeAux, hk]
      | inr lr =>
        rcases lr with ⟨l, r⟩
        have hsz := hnode u l r hk
        have hl_pos := hpos l
        have hr_pos := hpos r
        have hs : it.subSize u = (it.subSize u - 1) + 1 := by omega
        rw [subtree, hs]
        simp only [subtreeAux, hk]
        congr 1
        · rw [ih k (Nat.lt_succ_self k) l (by omega),
            ih (it.subSize u - 1) (by omega) l (by omega)]
        · rw [ih k (Nat.lt_succ_self k) r (by omega),
            ih (it.subSize u - 1) (by omega) r (by omega)]

/-- Fuel independence of `nodeHeightAux` given only the local size invariants. -/
private theorem nodeHeightAux_eq_of_size {it : IndexedTree n}
    (hpos : ∀ u, 0 < it.subSize u)
    (hleaf : ∀ u a, it.kind u = .inl a → it.subSize u = 1)
    (hnode : ∀ u l r, it.kind u = .inr (l, r) → it.subSize u = it.subSize l + it.subSize r) :
    ∀ k : ℕ, ∀ u : Fin (2 * n - 1), it.subSize u ≤ k →
      nodeHeightAux k it u = it.nodeHeight u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hle
    have hupos := hpos u
    cases k with
    | zero => omega
    | succ k =>
      cases hk : it.kind u with
      | inl a =>
        have hs := hleaf u a hk
        simp only [nodeHeight, hs, nodeHeightAux, hk]
      | inr lr =>
        rcases lr with ⟨l, r⟩
        have hsz := hnode u l r hk
        have hl_pos := hpos l
        have hr_pos := hpos r
        have hs : it.subSize u = (it.subSize u - 1) + 1 := by omega
        rw [nodeHeight, hs]
        simp only [nodeHeightAux, hk]
        rw [ih k (Nat.lt_succ_self k) l (by omega),
          ih (it.subSize u - 1) (by omega) l (by omega),
          ih k (Nat.lt_succ_self k) r (by omega),
          ih (it.subSize u - 1) (by omega) r (by omega)]

theorem ValidTree.subtree_leaf {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    {u : Fin (2 * n - 1)} {a : Fin n} (hk : it.kind u = .inl a) :
    it.subtree u = .leaf a := by
  have hs := hv.kind_leaf u a hk
  simp only [subtree, hs, subtreeAux, hk]

theorem ValidTree.subtree_node {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    {u l r : Fin (2 * n - 1)} (hk : it.kind u = .inr (l, r)) :
    it.subtree u = .node (it.subtree l) (it.subtree r) := by
  obtain ⟨hsz, _, _, _⟩ := hv.kind_node u l r hk
  have hl_pos := hv.subSize_pos l
  have hr_pos := hv.subSize_pos r
  have hstep : it.subSize u = (it.subSize u - 1) + 1 := by omega
  rw [subtree, hstep]
  simp only [subtreeAux, hk]
  have heq := subtreeAux_eq_of_size hv.subSize_pos hv.kind_leaf
    (fun v a b h ↦ (hv.kind_node v a b h).1)
  rw [heq _ l (by omega), heq _ r (by omega)]

theorem ValidTree.subSize_eq_leafCount {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : it.subSize u = (it.subtree u).leafCount := by
  induction hs : it.subSize u using Nat.strong_induction_on generalizing u with
  | ind s ih =>
    cases hk : it.kind u with
    | inl a =>
      rw [hv.subtree_leaf hk, UnorderedBTree.leafCount_leaf, ← hs]
      exact hv.kind_leaf u a hk
    | inr lr =>
      rcases lr with ⟨l, r⟩
      obtain ⟨hsz, _, _, _⟩ := hv.kind_node u l r hk
      have hl_pos := hv.subSize_pos l
      have hr_pos := hv.subSize_pos r
      rw [hv.subtree_node hk, UnorderedBTree.leafCount_node,
        ← ih (it.subSize l) (by omega) l rfl, ← ih (it.subSize r) (by omega) r rfl]
      omega

theorem ValidTree.nodeHeight_leaf {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    {u : Fin (2 * n - 1)} {a : Fin n} (hk : it.kind u = .inl a) :
    it.nodeHeight u = 0 := by
  have hs := hv.kind_leaf u a hk
  simp only [nodeHeight, hs, nodeHeightAux, hk]

theorem ValidTree.nodeHeight_node {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    {u l r : Fin (2 * n - 1)} (hk : it.kind u = .inr (l, r)) :
    it.nodeHeight u = 1 + max (it.nodeHeight l) (it.nodeHeight r) := by
  obtain ⟨hsz, _, _, _⟩ := hv.kind_node u l r hk
  have hl_pos := hv.subSize_pos l
  have hr_pos := hv.subSize_pos r
  have hstep : it.subSize u = (it.subSize u - 1) + 1 := by omega
  rw [nodeHeight, hstep]
  simp only [nodeHeightAux, hk]
  have heq := nodeHeightAux_eq_of_size hv.subSize_pos hv.kind_leaf
    (fun v a b h ↦ (hv.kind_node v a b h).1)
  rw [heq _ l (by omega), heq _ r (by omega)]

theorem ValidTree.nodeHeight_lt_subSize {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : it.nodeHeight u < it.subSize u := by
  induction hs : it.subSize u using Nat.strong_induction_on generalizing u with
  | ind s ih =>
    cases hk : it.kind u with
    | inl a =>
      have h1 := hv.kind_leaf u a hk
      rw [hv.nodeHeight_leaf hk]
      omega
    | inr lr =>
      rcases lr with ⟨l, r⟩
      obtain ⟨hsz, _, _, _⟩ := hv.kind_node u l r hk
      have hl_pos := hv.subSize_pos l
      have hr_pos := hv.subSize_pos r
      have h1 := ih (it.subSize l) (by omega) l rfl
      have h2 := ih (it.subSize r) (by omega) r rfl
      rw [hv.nodeHeight_node hk]
      omega

/-- Ancestor relation on node identifiers: `IsAncestor it u v` means `u` is an ancestor of `v`. -/
inductive IsAncestor (it : IndexedTree n) (u : Fin (2 * n - 1)) : Fin (2 * n - 1) → Prop
  | refl : IsAncestor it u u
  | step {v w : Fin (2 * n - 1)} :
      it.parent v = some w → IsAncestor it u w → IsAncestor it u v

theorem IsAncestor.trans {it : IndexedTree n} {u v w : Fin (2 * n - 1)}
    (h₁ : IsAncestor it u v) (h₂ : IsAncestor it v w) : IsAncestor it u w := by
  induction h₂ with
  | refl => exact h₁
  | step hp _ ih => exact .step hp ih

theorem ValidTree.subSize_le_of_isAncestor {it : IndexedTree n} {T : HCTree n}
    (hv : ValidTree it T) {u v : Fin (2 * n - 1)} (h : IsAncestor it u v) :
    it.subSize v ≤ it.subSize u := by
  induction h with
  | refl => exact le_rfl
  | @step a b hp _ ih =>
    obtain ⟨l, r, hk, hmem⟩ := hv.parent_some a b hp
    obtain ⟨hsz, _, _, _⟩ := hv.kind_node b l r hk
    rcases hmem with rfl | rfl <;> omega

theorem ValidTree.eq_of_isAncestor_and_subSize_eq {it : IndexedTree n} {T : HCTree n}
    (hv : ValidTree it T) {u v : Fin (2 * n - 1)} (h : IsAncestor it u v)
    (hsz : it.subSize v = it.subSize u) : v = u := by
  cases h with
  | refl => rfl
  | step hp hanc =>
    rename_i b
    obtain ⟨l, r, hk, hmem⟩ := hv.parent_some v b hp
    obtain ⟨hs, _, _, _⟩ := hv.kind_node b l r hk
    have hle := hv.subSize_le_of_isAncestor hanc
    have hl := hv.subSize_pos l
    have hr := hv.subSize_pos r
    rcases hmem with rfl | rfl <;> omega

/-- Every node identifier `u` has `it.root` as an ancestor. -/
theorem ValidTree.root_isAncestor {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : IsAncestor it it.root u := by
  induction hc : (Finset.univ.filter (fun v : Fin (2 * n - 1) ↦ it.subSize u < it.subSize v)).card
      using Nat.strong_induction_on generalizing u with
  | ind c ih =>
    cases hp : it.parent u with
    | none =>
      have hu : u = it.root := (hv.parent_none_iff u).mp hp
      subst hu
      exact .refl
    | some p =>
      obtain ⟨l, r, hkp, hmem⟩ := hv.parent_some u p hp
      obtain ⟨hsz, _, _, _⟩ := hv.kind_node p l r hkp
      have hlt : it.subSize u < it.subSize p := by
        have hl := hv.subSize_pos l
        have hr := hv.subSize_pos r
        rcases hmem with rfl | rfl <;> omega
      have hssub :
          Finset.univ.filter (fun v ↦ it.subSize p < it.subSize v) ⊂
            Finset.univ.filter (fun v ↦ it.subSize u < it.subSize v) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv' ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
          omega
        · have hp_in : p ∈ Finset.univ.filter (fun v ↦ it.subSize u < it.subSize v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩
          rw [← heq] at hp_in
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_in
          omega
      exact .step hp (ih _ (hc ▸ Finset.card_lt_card hssub) p rfl)

theorem ValidTree.hasSubtree_of_isAncestor {it : IndexedTree n} {T : HCTree n}
    (hv : ValidTree it T) {u v : Fin (2 * n - 1)} (h : IsAncestor it u v) :
    (it.subtree u).HasSubtree (it.subtree v) := by
  induction h with
  | refl => exact .refl _
  | @step a b hp _ ih =>
    obtain ⟨l, r, hkb, hmem⟩ := hv.parent_some a b hp
    rw [hv.subtree_node hkb] at ih
    rcases hmem with rfl | rfl
    · exact ih.trans (.left (.refl _))
    · exact ih.trans (.right (.refl _))

/-- Every node `u` of a valid `IndexedTree` represents a subtree of `T`. -/
theorem ValidTree.hasSubtree {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : T.toUnorderedBTree.HasSubtree (it.subtree u) := by
  rw [← hv.subtree_root]
  exact hv.hasSubtree_of_isAncestor (hv.root_isAncestor u)

theorem ValidTree.subtree_isUniqueLeaf {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : (it.subtree u).IsUniqueLeaf :=
  (hv.hasSubtree u).isUniqueLeaf T.isUniqueLeaf

theorem ValidTree.subSize_le_order {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : it.subSize u ≤ n := by
  have h := (hv.hasSubtree u).leafCount_le
  rw [T.leafCount_eq] at h
  rw [hv.subSize_eq_leafCount u]
  exact h

theorem ValidTree.nodeHeight_lt_nodes {it : IndexedTree n} {T : HCTree n} (hv : ValidTree it T)
    (u : Fin (2 * n - 1)) : it.nodeHeight u < 2 * n - 1 := by
  have h1 := hv.nodeHeight_lt_subSize u
  have h2 := hv.subSize_le_order u
  have h3 := T.order_pos
  omega

/-- Every subtree of `T` is realized at some node identifier `u : Fin (2 * n - 1)`. -/
theorem ValidTree.exists_node_of_hasSubtree {it : IndexedTree n} {T : HCTree n}
    (hv : ValidTree it T) {s : UnorderedBTree (Fin n)} (hsub : T.toUnorderedBTree.HasSubtree s) :
    ∃ u : Fin (2 * n - 1), it.subtree u = s := by
  have haux : ∀ {t s' : UnorderedBTree (Fin n)}, t.HasSubtree s' →
      (∃ u : Fin (2 * n - 1), it.subtree u = t) →
      ∃ v : Fin (2 * n - 1), it.subtree v = s' := by
    intro t s' hts
    induction hts with
    | refl _ => exact id
    | @left l r _ hsub' ih =>
      rintro ⟨u, hu⟩
      cases hk : it.kind u with
      | inl a =>
        rw [hv.subtree_leaf hk] at hu
        exact absurd hu (UnorderedBTree.leaf_ne_node a l r)
      | inr ab =>
        rcases ab with ⟨a, b⟩
        rw [hv.subtree_node hk] at hu
        rcases UnorderedBTree.node_eq_node_iff.mp hu with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ih ⟨a, ha⟩
        · exact ih ⟨b, hb⟩
  exact haux hsub ⟨it.root, hv.subtree_root⟩

/-! ### Existence of a valid `IndexedTree` for every `HCTree n` -/

/-- Auxiliary tree representation with arbitrary node count `m` for DFS preorder indexing. -/
private structure RawTree (n m : ℕ) where
  root : Fin m
  kind : Fin m → Fin n ⊕ (Fin m × Fin m)
  parent : Fin m → Option (Fin m)
  subSize : Fin m → ℕ
  root_eq : root.1 = 0
  parent_none_iff : ∀ u, parent u = none ↔ u = root
  subSize_pos : ∀ u, 0 < subSize u
  kind_leaf : ∀ u a, kind u = .inl a → subSize u = 1
  kind_node : ∀ u l r, kind u = .inr (l, r) →
    subSize u = subSize l + subSize r ∧ l ≠ r ∧ parent l = some u ∧ parent r = some u
  parent_some : ∀ v u, parent v = some u → ∃ l r, kind u = .inr (l, r) ∧ (v = l ∨ v = r)

private def rawSubtreeAux {n m : ℕ} (hn : 0 < n) :
    ℕ → RawTree n m → Fin m → UnorderedBTree (Fin n)
  | 0, rt, u =>
    match rt.kind u with
    | .inl a => .leaf a
    | .inr _ => .leaf ⟨0, hn⟩
  | fuel + 1, rt, u =>
    match rt.kind u with
    | .inl a => .leaf a
    | .inr (l, r) => .node (rawSubtreeAux hn fuel rt l) (rawSubtreeAux hn fuel rt r)

/-- Build a preorder-indexed `RawTree` from any `OrderedBTree (Fin n)`. -/
private def rawTreeOfOrdered {n : ℕ} (hn : 0 < n) :
    (o : OrderedBTree (Fin n)) →
      { rt : RawTree n o.nodeCount //
          ∀ k, o.leafCount ≤ k → rawSubtreeAux hn k rt rt.root = o.toUnordered ∧
            rt.subSize rt.root = o.leafCount }
  | .leaf a =>
    let rt : RawTree n 1 :=
      { root := ⟨0, Nat.zero_lt_one⟩
        kind := fun _ ↦ .inl a
        parent := fun _ ↦ none
        subSize := fun _ ↦ 1
        root_eq := rfl
        parent_none_iff := fun u ↦ ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ rfl⟩
        subSize_pos := fun _ ↦ Nat.zero_lt_one
        kind_leaf := fun _ _ _ ↦ rfl
        kind_node := fun _ _ _ h ↦ by cases h
        parent_some := fun _ _ h ↦ by cases h }
    ⟨rt, fun k hk ↦ by
      cases k with
      | zero => simp only [OrderedBTree.leafCount_leaf] at hk; omega
      | succ k => simp [rt, rawSubtreeAux]⟩
  | .node l r =>
    let ⟨rtl, hrtl⟩ := rawTreeOfOrdered hn l
    let ⟨rtr, hrtr⟩ := rawTreeOfOrdered hn r
    let ml := l.nodeCount
    let mr := r.nodeCount
    have hml_pos : 0 < ml := by
      have := l.nodeCount_add_one; have := l.leafCount_pos; omega
    have hmr_pos : 0 < mr := by
      have := r.nodeCount_add_one; have := r.leafCount_pos; omega
    let m := 1 + ml + mr
    let embL : Fin ml → Fin m := fun i ↦ ⟨1 + i.1, by omega⟩
    let embR : Fin mr → Fin m := fun j ↦ ⟨1 + ml + j.1, by omega⟩
    have hembL_inj : Function.Injective embL := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [embL] at this; omega)
    have hembR_inj : Function.Injective embR := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [embR] at this; omega)
    let r0 : Fin m := ⟨0, by omega⟩
    let kindFn : Fin m → Fin n ⊕ (Fin m × Fin m) := fun u ↦
      if h0 : u.1 = 0 then .inr (embL rtl.root, embR rtr.root)
      else if hL : u.1 ≤ ml then
        match rtl.kind ⟨u.1 - 1, by omega⟩ with
        | .inl a => .inl a
        | .inr (a, b) => .inr (embL a, embL b)
      else
        match rtr.kind ⟨u.1 - 1 - ml, by omega⟩ with
        | .inl a => .inl a
        | .inr (a, b) => .inr (embR a, embR b)
    let parentFn : Fin m → Option (Fin m) := fun u ↦
      if h0 : u.1 = 0 then none
      else if hL : u.1 ≤ ml then
        match rtl.parent ⟨u.1 - 1, by omega⟩ with
        | none => some r0
        | some p => some (embL p)
      else
        match rtr.parent ⟨u.1 - 1 - ml, by omega⟩ with
        | none => some r0
        | some p => some (embR p)
    let sizeFn : Fin m → ℕ := fun u ↦
      if h0 : u.1 = 0 then rtl.subSize rtl.root + rtr.subSize rtr.root
      else if hL : u.1 ≤ ml then rtl.subSize ⟨u.1 - 1, by omega⟩
      else rtr.subSize ⟨u.1 - 1 - ml, by omega⟩
    have hL_kind : ∀ i : Fin ml, kindFn (embL i) =
        match rtl.kind i with
        | .inl a => .inl a
        | .inr (a, b) => .inr (embL a, embL b) := by
      intro i
      have h1 : (embL i).1 ≠ 0 := by dsimp [embL]; omega
      have h2 : (embL i).1 ≤ ml := by dsimp [embL]; omega
      simp only [kindFn, h1, ↓reduceDIte, h2]
      have hi : (⟨(embL i).1 - 1, by omega⟩ : Fin ml) = i := Fin.ext (by dsimp [embL]; omega)
      rw [hi]
    have hR_kind : ∀ j : Fin mr, kindFn (embR j) =
        match rtr.kind j with
        | .inl a => .inl a
        | .inr (a, b) => .inr (embR a, embR b) := by
      intro j
      have h1 : (embR j).1 ≠ 0 := by dsimp [embR]; omega
      have h2 : ¬ ((embR j).1 ≤ ml) := by dsimp [embR]; omega
      simp only [kindFn, h1, ↓reduceDIte, h2]
      have hj : (⟨(embR j).1 - 1 - ml, by omega⟩ : Fin mr) = j :=
        Fin.ext (by dsimp [embR]; omega)
      rw [hj]
    have hL_parent : ∀ i : Fin ml, parentFn (embL i) =
        match rtl.parent i with
        | none => some r0
        | some p => some (embL p) := by
      intro i
      have h1 : (embL i).1 ≠ 0 := by dsimp [embL]; omega
      have h2 : (embL i).1 ≤ ml := by dsimp [embL]; omega
      simp only [parentFn, h1, ↓reduceDIte, h2]
      have hi : (⟨(embL i).1 - 1, by omega⟩ : Fin ml) = i := Fin.ext (by dsimp [embL]; omega)
      rw [hi]
    have hR_parent : ∀ j : Fin mr, parentFn (embR j) =
        match rtr.parent j with
        | none => some r0
        | some p => some (embR p) := by
      intro j
      have h1 : (embR j).1 ≠ 0 := by dsimp [embR]; omega
      have h2 : ¬ ((embR j).1 ≤ ml) := by dsimp [embR]; omega
      simp only [parentFn, h1, ↓reduceDIte, h2]
      have hj : (⟨(embR j).1 - 1 - ml, by omega⟩ : Fin mr) = j :=
        Fin.ext (by dsimp [embR]; omega)
      rw [hj]
    have hL_size : ∀ i : Fin ml, sizeFn (embL i) = rtl.subSize i := by
      intro i
      have h1 : (embL i).1 ≠ 0 := by dsimp [embL]; omega
      have h2 : (embL i).1 ≤ ml := by dsimp [embL]; omega
      simp only [sizeFn, h1, ↓reduceDIte, h2]
      have hi : (⟨(embL i).1 - 1, by omega⟩ : Fin ml) = i := Fin.ext (by dsimp [embL]; omega)
      rw [hi]
    have hR_size : ∀ j : Fin mr, sizeFn (embR j) = rtr.subSize j := by
      intro j
      have h1 : (embR j).1 ≠ 0 := by dsimp [embR]; omega
      have h2 : ¬ ((embR j).1 ≤ ml) := by dsimp [embR]; omega
      simp only [sizeFn, h1, ↓reduceDIte, h2]
      have hj : (⟨(embR j).1 - 1 - ml, by omega⟩ : Fin mr) = j :=
        Fin.ext (by dsimp [embR]; omega)
      rw [hj]
    let rt : RawTree n m :=
      { root := r0
        kind := kindFn
        parent := parentFn
        subSize := sizeFn
        root_eq := rfl
        parent_none_iff := by
          intro u
          constructor
          · intro hp
            by_cases h0 : u.1 = 0
            · exact Fin.ext h0
            · by_cases hL : u.1 ≤ ml
              · simp only [parentFn, h0, ↓reduceDIte, hL] at hp
                cases h : rtl.parent ⟨u.1 - 1, by omega⟩ <;> simp [h] at hp
              · simp only [parentFn, h0, ↓reduceDIte, hL] at hp
                cases h : rtr.parent ⟨u.1 - 1 - ml, by omega⟩ <;> simp [h] at hp
          · rintro rfl
            simp only [parentFn, r0, ↓reduceDIte]
        subSize_pos := by
          intro u
          by_cases h0 : u.1 = 0
          · simp only [sizeFn, h0, ↓reduceDIte]
            exact Nat.add_pos_left (rtl.subSize_pos _) _
          · by_cases hL : u.1 ≤ ml
            · simp only [sizeFn, h0, ↓reduceDIte, hL]
              exact rtl.subSize_pos _
            · simp only [sizeFn, h0, ↓reduceDIte, hL]
              exact rtr.subSize_pos _
        kind_leaf := by
          intro u a hk
          by_cases h0 : u.1 = 0
          · simp only [kindFn, h0, ↓reduceDIte] at hk
            cases hk
          · by_cases hL : u.1 ≤ ml
            · simp only [kindFn, h0, ↓reduceDIte, hL] at hk
              simp only [sizeFn, h0, ↓reduceDIte, hL]
              cases hkl : rtl.kind ⟨u.1 - 1, by omega⟩ with
              | inl b => exact rtl.kind_leaf _ b hkl
              | inr ab => rw [hkl] at hk; cases hk
            · simp only [kindFn, h0, ↓reduceDIte, hL] at hk
              simp only [sizeFn, h0, ↓reduceDIte, hL]
              cases hkr : rtr.kind ⟨u.1 - 1 - ml, by omega⟩ with
              | inl b => exact rtr.kind_leaf _ b hkr
              | inr ab => rw [hkr] at hk; cases hk
        kind_node := by
          intro u c₁ c₂ hk
          by_cases h0 : u.1 = 0
          · simp only [kindFn, h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩
            have hu : u = r0 := Fin.ext h0
            subst hu
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [sizeFn, r0, ↓reduceDIte, hL_size, hR_size]
            · intro heq
              have := congrArg Fin.val heq
              dsimp only [embL, embR] at this
              omega
            · rw [hL_parent, (rtl.parent_none_iff rtl.root).mpr rfl]
            · rw [hR_parent, (rtr.parent_none_iff rtr.root).mpr rfl]
          · by_cases hL : u.1 ≤ ml
            · let i : Fin ml := ⟨u.1 - 1, by omega⟩
              have hui : u = embL i := Fin.ext (by dsimp [embL, i]; omega)
              rw [hui, hL_kind] at hk
              cases hki : rtl.kind i with
              | inl _ => rw [hki] at hk; cases hk
              | inr ab =>
                rcases ab with ⟨a, b⟩
                rw [hki] at hk
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
                rcases hk with ⟨rfl, rfl⟩
                obtain ⟨hsz, hne, hpa, hpb⟩ := rtl.kind_node i a b hki
                refine ⟨by rw [hui, hL_size, hL_size, hL_size, hsz],
                  fun h ↦ hne (hembL_inj h), ?_, ?_⟩
                · rw [hL_parent, hpa, hui]
                · rw [hL_parent, hpb, hui]
            · let j : Fin mr := ⟨u.1 - 1 - ml, by omega⟩
              have huj : u = embR j := Fin.ext (by dsimp [embR, j]; omega)
              rw [huj, hR_kind] at hk
              cases hkj : rtr.kind j with
              | inl _ => rw [hkj] at hk; cases hk
              | inr ab =>
                rcases ab with ⟨a, b⟩
                rw [hkj] at hk
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
                rcases hk with ⟨rfl, rfl⟩
                obtain ⟨hsz, hne, hpa, hpb⟩ := rtr.kind_node j a b hkj
                refine ⟨by rw [huj, hR_size, hR_size, hR_size, hsz],
                  fun h ↦ hne (hembR_inj h), ?_, ?_⟩
                · rw [hR_parent, hpa, huj]
                · rw [hR_parent, hpb, huj]
        parent_some := by
          intro v u hp
          by_cases h0 : v.1 = 0
          · simp only [parentFn, h0, ↓reduceDIte] at hp
            cases hp
          · by_cases hL : v.1 ≤ ml
            · let i : Fin ml := ⟨v.1 - 1, by omega⟩
              have hvi : v = embL i := Fin.ext (by dsimp [embL, i]; omega)
              rw [hvi, hL_parent] at hp
              cases hpi : rtl.parent i with
              | none =>
                rw [hpi] at hp
                simp only [Option.some.injEq] at hp
                have hur : u = r0 := hp.symm
                have hiroot : i = rtl.root := (rtl.parent_none_iff i).mp hpi
                rw [hiroot] at hvi
                rw [hur]
                exact ⟨embL rtl.root, embR rtr.root, by simp only [kindFn, r0, ↓reduceDIte],
                  Or.inl hvi⟩
              | some p =>
                rw [hpi] at hp
                simp only [Option.some.injEq] at hp
                have hup : u = embL p := hp.symm
                obtain ⟨a, b, hkp, hmem⟩ := rtl.parent_some i p hpi
                refine ⟨embL a, embL b, by rw [hup, hL_kind, hkp], ?_⟩
                rcases hmem with rfl | rfl
                · exact Or.inl hvi
                · exact Or.inr hvi
            · let j : Fin mr := ⟨v.1 - 1 - ml, by omega⟩
              have hvj : v = embR j := Fin.ext (by dsimp [embR, j]; omega)
              rw [hvj, hR_parent] at hp
              cases hpj : rtr.parent j with
              | none =>
                rw [hpj] at hp
                simp only [Option.some.injEq] at hp
                have hur : u = r0 := hp.symm
                have hjroot : j = rtr.root := (rtr.parent_none_iff j).mp hpj
                rw [hjroot] at hvj
                rw [hur]
                exact ⟨embL rtl.root, embR rtr.root, by simp only [kindFn, r0, ↓reduceDIte],
                  Or.inr hvj⟩
              | some p =>
                rw [hpj] at hp
                simp only [Option.some.injEq] at hp
                have hup : u = embR p := hp.symm
                obtain ⟨a, b, hkp, hmem⟩ := rtr.parent_some j p hpj
                refine ⟨embR a, embR b, by rw [hup, hR_kind, hkp], ?_⟩
                rcases hmem with rfl | rfl
                · exact Or.inl hvj
                · exact Or.inr hvj }
    have hL_sub : ∀ k (i : Fin ml), rawSubtreeAux hn k rt (embL i) = rawSubtreeAux hn k rtl i := by
      intro k
      induction k with
      | zero =>
        intro i
        simp only [rawSubtreeAux, rt, hL_kind]
        cases rtl.kind i <;> rfl
      | succ k ih =>
        intro i
        simp only [rawSubtreeAux, rt, hL_kind]
        cases rtl.kind i with
        | inl a => rfl
        | inr ab => dsimp only; rw [ih ab.1, ih ab.2]
    have hR_sub : ∀ k (j : Fin mr), rawSubtreeAux hn k rt (embR j) = rawSubtreeAux hn k rtr j := by
      intro k
      induction k with
      | zero =>
        intro j
        simp only [rawSubtreeAux, rt, hR_kind]
        cases rtr.kind j <;> rfl
      | succ k ih =>
        intro j
        simp only [rawSubtreeAux, rt, hR_kind]
        cases rtr.kind j with
        | inl a => rfl
        | inr ab => dsimp only; rw [ih ab.1, ih ab.2]
    ⟨rt, fun k hk ↦ by
      have hlp := l.leafCount_pos
      have hrp := r.leafCount_pos
      cases k with
      | zero => simp only [OrderedBTree.leafCount_node] at hk; omega
      | succ k =>
        simp only [OrderedBTree.leafCount_node] at hk
        obtain ⟨hl_eq, hl_sz⟩ := hrtl k (by omega)
        obtain ⟨hr_eq, hr_sz⟩ := hrtr k (by omega)
        refine ⟨?_, ?_⟩
        · have hrootk : rt.kind rt.root = .inr (embL rtl.root, embR rtr.root) := by
            simp only [rt, kindFn, r0, ↓reduceDIte]
          change (match rt.kind rt.root with
            | .inl a => UnorderedBTree.leaf a
            | .inr (a, b) =>
              UnorderedBTree.node (rawSubtreeAux hn k rt a) (rawSubtreeAux hn k rt b)) = _
          rw [hrootk]
          dsimp only
          rw [hL_sub, hR_sub, hl_eq, hr_eq, UnorderedBTree.toUnordered_node]
        · simp only [rt, sizeFn, r0, ↓reduceDIte, hl_sz, hr_sz, OrderedBTree.leafCount_node]⟩

/-- Every HC tree `T` of order `n` admits a valid indexed representation `it : IndexedTree n`
on `m = 2n - 1` nodes (`main.tex:843-845`). -/
theorem exists_indexedTree {n : ℕ} (T : HCTree n) :
    ∃ it : IndexedTree n, ValidTree it T := by
  obtain ⟨o, ho⟩ := T.toUnorderedBTree.exists_ordered_rep
  have hn : 0 < n := T.order_pos
  have hlc : o.leafCount = n := by
    rw [← UnorderedBTree.leafCount_toUnordered, ho, T.leafCount_eq]
  have hnc : o.nodeCount = 2 * n - 1 := by
    have := o.nodeCount_add_one
    omega
  obtain ⟨rt, hrt⟩ := rawTreeOfOrdered hn o
  let e : Fin o.nodeCount ≃ Fin (2 * n - 1) := finCongr hnc
  let it : IndexedTree n :=
    { root := e rt.root
      kind := fun u ↦
        match rt.kind (e.symm u) with
        | .inl a => .inl a
        | .inr (l, r) => .inr (e l, e r)
      parent := fun u ↦ (rt.parent (e.symm u)).map e
      subSize := fun u ↦ rt.subSize (e.symm u) }
  have hsub_eq : ∀ k (u : Fin o.nodeCount),
      subtreeAux k it (e u) = rawSubtreeAux hn k rt u := by
    intro k
    induction k with
    | zero =>
      intro u
      simp only [subtreeAux, rawSubtreeAux, it, Equiv.symm_apply_apply]
      cases rt.kind u <;> rfl
    | succ k ih =>
      intro u
      simp only [subtreeAux, rawSubtreeAux, it, Equiv.symm_apply_apply]
      cases rt.kind u with
      | inl a => rfl
      | inr ab => dsimp only; rw [ih ab.1, ih ab.2]
  refine ⟨it, ?_⟩
  refine
    { parent_none_iff := fun u ↦ by
        simp only [it, Option.map_eq_none_iff, rt.parent_none_iff]
        exact ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ by subst h; simp⟩
      subSize_pos := fun u ↦ rt.subSize_pos _
      kind_leaf := fun u a hk ↦ by
        simp only [it] at hk ⊢
        cases hku : rt.kind (e.symm u) with
        | inl b => exact rt.kind_leaf _ b hku
        | inr _ => rw [hku] at hk; cases hk
      kind_node := fun u l r hk ↦ by
        simp only [it] at hk ⊢
        cases hku : rt.kind (e.symm u) with
        | inl _ => rw [hku] at hk; cases hk
        | inr ab =>
          rcases ab with ⟨a, b⟩
          rw [hku] at hk
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, rfl⟩
          obtain ⟨hsz, hne, hpa, hpb⟩ := rt.kind_node (e.symm u) a b hku
          refine ⟨by simpa only [Equiv.symm_apply_apply] using hsz,
            fun h ↦ hne (e.injective h), ?_, ?_⟩
          · simp [hpa]
          · simp [hpb]
      parent_some := fun v u hp ↦ by
        simp only [it, Option.map_eq_some_iff] at hp
        rcases hp with ⟨p, hpp, rfl⟩
        obtain ⟨a, b, hkp, hmem⟩ := rt.parent_some (e.symm v) p hpp
        refine ⟨e a, e b, by simp [it, hkp], ?_⟩
        rcases hmem with h1 | h2
        · exact Or.inl (by simpa using congrArg e h1)
        · exact Or.inr (by simpa using congrArg e h2)
      subtree_root := by
        obtain ⟨heq, hsz⟩ := hrt o.leafCount le_rfl
        rw [subtree]
        have hisz : it.subSize it.root = o.leafCount := by
          simp only [it, Equiv.symm_apply_apply, hsz]
        rw [hisz, hsub_eq, heq, ho] }

end IndexedTree

/-! ### Interchange moves and `O(1)` pointer updates -/

/-- Specification of a concrete interchange move on an indexed tree: at the edge `(nodeX, y)`,
swap `nodeX`'s left child (`swapLeft = true`) or right child (`swapLeft = false`) with `nodeX`'s
sibling under `y`. -/
@[ext]
structure InterchangeMove (n : ℕ) where
  /-- The non-leaf endpoint `x` of the edge `(x, y)`. -/
  nodeX : Fin (2 * n - 1)
  /-- Whether to swap `x`'s left child (`true`) or right child (`false`) with `x`'s sibling. -/
  swapLeft : Bool
  deriving DecidableEq

/-- Resolve the 4-tuple `(y, stay, z, z')` associated with `mv` on `it`:
`y` is the parent of `x = mv.nodeX`, `stay` is the child of `x` that remains under `x`, `z` is
the child of `x` being swapped out, and `z'` is `x`'s sibling under `y` being swapped in. -/
def moveEndpoints {n : ℕ} (it : IndexedTree n) (mv : InterchangeMove n) :
    Option (Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1)) :=
  match it.kind mv.nodeX, it.parent mv.nodeX with
  | .inr (a, b), some y =>
    match it.kind y with
    | .inr (y₁, y₂) =>
      let z' := if y₁ = mv.nodeX then y₂ else y₁
      let (stay, z) := if mv.swapLeft then (b, a) else (a, b)
      some (y, stay, z, z')
    | .inl _ => none
  | _, _ => none

/-- Evaluating `moveEndpoints` on an internal non-root node `mv.nodeX` with internal parent `y`. -/
theorem moveEndpoints_eq_some {n : ℕ} {it : IndexedTree n} {mv : InterchangeMove n}
    {a b y y₁ y₂ : Fin (2 * n - 1)}
    (hkx : it.kind mv.nodeX = .inr (a, b)) (hpx : it.parent mv.nodeX = some y)
    (hky : it.kind y = .inr (y₁, y₂)) :
    moveEndpoints it mv =
      some (y, if mv.swapLeft then b else a, if mv.swapLeft then a else b,
        if y₁ = mv.nodeX then y₂ else y₁) := by
  unfold moveEndpoints
  cases mv.swapLeft <;> simp [hkx, hpx, hky]

/-- A move `mv` is valid on `it` iff its edge `(x, y)` exists with non-leaf `x`. -/
def IsValidMove {n : ℕ} (it : IndexedTree n) (mv : InterchangeMove n) : Prop :=
  (moveEndpoints it mv).isSome

theorem isValidMove_iff {n : ℕ} (it : IndexedTree n) (mv : InterchangeMove n) :
    IsValidMove it mv ↔ (moveEndpoints it mv).isSome := Iff.rfl

/-- Update the indexed tree pointers in `O(1)` time when applying `mv` (`main.tex:854-856`). -/
def applyMoveTree {n : ℕ} (it : IndexedTree n) (mv : InterchangeMove n) : IndexedTree n :=
  match moveEndpoints it mv with
  | none => it
  | some (y, stay, z, z') =>
    let x := mv.nodeX
    { root := it.root
      kind := fun u ↦
        if u = x then .inr (stay, z')
        else if u = y then .inr (x, z)
        else it.kind u
      parent := fun u ↦
        if u = z' then some x
        else if u = z then some y
        else it.parent u
      subSize := fun u ↦
        if u = x then it.subSize stay + it.subSize z'
        else it.subSize u }

/-- Geometric properties of the nodes `(mv.nodeX, y, stay, z, z')` involved in a valid move. -/
theorem moveEndpoints_spec {n : ℕ} {it : IndexedTree n} {T : HCTree n}
    (hv : IndexedTree.ValidTree it T) {mv : InterchangeMove n}
    {y stay z z' : Fin (2 * n - 1)}
    (hep : moveEndpoints it mv = some (y, stay, z, z')) :
    let x := mv.nodeX
    it.parent x = some y ∧
      it.subtree x = .node (it.subtree stay) (it.subtree z) ∧
      it.subtree y = .node (it.subtree x) (it.subtree z') ∧
      it.subSize x = it.subSize stay + it.subSize z ∧
      it.subSize y = it.subSize x + it.subSize z' ∧
      it.parent stay = some x ∧ it.parent z = some x ∧ it.parent z' = some y ∧
      stay ≠ z ∧ x ≠ z' ∧ x ≠ y ∧ stay ≠ x ∧ z ≠ x ∧ z' ≠ x ∧
      stay ≠ y ∧ z ≠ y ∧ z' ≠ y ∧ stay ≠ z' ∧ z ≠ z' ∧
      x ≠ it.root ∧ z ≠ it.root ∧ z' ≠ it.root := by
  dsimp only
  set x := mv.nodeX
  unfold moveEndpoints at hep
  cases hkx : it.kind x with
  | inl _ => simp [x, hkx] at hep
  | inr ab =>
    rcases ab with ⟨a, b⟩
    cases hpx : it.parent x with
    | none => simp [x, hkx, hpx] at hep
    | some p =>
      cases hkp : it.kind p with
      | inl _ => simp [x, hkx, hpx, hkp] at hep
      | inr ylr =>
        rcases ylr with ⟨y₁, y₂⟩
        simp only [x, hkx, hpx, hkp, Option.some.injEq, Prod.mk.injEq] at hep
        rcases hep with ⟨hpy_eq, hstay, hz, hz'⟩
        subst p
        obtain ⟨hszx, hab_ne, hpa, hpb⟩ := hv.kind_node x a b hkx
        obtain ⟨hszy, hy_ne, hpy₁, hpy₂⟩ := hv.kind_node y y₁ y₂ hkp
        obtain ⟨l', r', hkp', hxmem⟩ := hv.parent_some x y hpx
        rw [hkp] at hkp'
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hkp'
        rcases hkp' with ⟨rfl, rfl⟩
        have hstay_z : (stay = a ∧ z = b) ∨ (stay = b ∧ z = a) := by
          cases hsw : mv.swapLeft <;> simp [hsw] at hstay hz
          · exact Or.inl ⟨hstay.symm, hz.symm⟩
          · exact Or.inr ⟨hstay.symm, hz.symm⟩
        have hz'_cases : (y₁ = x ∧ z' = y₂) ∨ (y₂ = x ∧ z' = y₁) := by
          rcases hxmem with rfl | rfl
          · exact Or.inl ⟨rfl, by simp [x] at hz'; exact hz'.symm⟩
          · exact Or.inr ⟨rfl, by simp [x, hy_ne] at hz'; exact hz'.symm⟩
        have hsub_x : it.subtree x = .node (it.subtree stay) (it.subtree z) := by
          rw [hv.subtree_node hkx]
          rcases hstay_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact UnorderedBTree.node_comm _ _
        have hsub_y : it.subtree y = .node (it.subtree x) (it.subtree z') := by
          rw [hv.subtree_node hkp]
          rcases hz'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact UnorderedBTree.node_comm _ _
        have hsz_x : it.subSize x = it.subSize stay + it.subSize z := by
          rcases hstay_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hsz_y : it.subSize y = it.subSize x + it.subSize z' := by
          rcases hz'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hp_stay : it.parent stay = some x := by
          rcases hstay_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hp_z : it.parent z = some x := by
          rcases hstay_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hp_z' : it.parent z' = some y := by
          rcases hz'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hstay_ne_z : stay ≠ z := by
          rcases hstay_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab_ne
          · exact hab_ne.symm
        have hx_ne_z' : x ≠ z' := by
          rcases hz'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy_ne
          · exact hy_ne.symm
        have hpos_stay := hv.subSize_pos stay
        have hpos_z := hv.subSize_pos z
        have hpos_z' := hv.subSize_pos z'
        have hx_ne_y : x ≠ y := by intro h; rw [h] at hsz_y; omega
        have hstay_ne_x : stay ≠ x := by intro h; rw [h] at hsz_x; omega
        have hz_ne_x : z ≠ x := by intro h; rw [h] at hsz_x; omega
        have hz'_ne_x : z' ≠ x := hx_ne_z'.symm
        have hstay_ne_y : stay ≠ y := by intro h; rw [h] at hsz_x; omega
        have hz_ne_y : z ≠ y := by intro h; rw [h] at hsz_x; omega
        have hz'_ne_y : z' ≠ y := by intro h; rw [h] at hsz_y; omega
        have hstay_ne_z' : stay ≠ z' := by
          intro h; rw [h, hp_z'] at hp_stay; exact hx_ne_y (Option.some.inj hp_stay).symm
        have hz_ne_z' : z ≠ z' := by
          intro h; rw [h, hp_z'] at hp_z; exact hx_ne_y (Option.some.inj hp_z).symm
        have hx_ne_root : x ≠ it.root := by
          intro h; have := (hv.parent_none_iff x).mpr h; rw [hpx] at this; cases this
        have hz_ne_root : z ≠ it.root := by
          intro h; have := (hv.parent_none_iff z).mpr h; rw [hp_z] at this; cases this
        have hz'_ne_root : z' ≠ it.root := by
          intro h; have := (hv.parent_none_iff z').mpr h; rw [hp_z'] at this; cases this
        exact ⟨rfl, hsub_x, hsub_y, hsz_x, hsz_y, hp_stay, hp_z, hp_z',
          hstay_ne_z, hx_ne_z', hx_ne_y, hstay_ne_x, hz_ne_x, hz'_ne_x,
          hstay_ne_y, hz_ne_y, hz'_ne_y, hstay_ne_z', hz_ne_z',
          hx_ne_root, hz_ne_root, hz'_ne_root⟩

/-- Applying a valid `InterchangeMove` via `applyMoveTree` yields a valid `IndexedTree` for an
HC tree `T'` obtained from `T` by a single interchange, preserves leaf sets for every node
`u ≠ mv.nodeX`, sets `(subtree x).leaves = stay.leaves ∪ z'.leaves`, and changes revenue by
`|z| w(stay, z') - |z'| w(stay, z)`. -/
theorem applyMoveTree_valid {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, w i j = w j i)
    {it : IndexedTree n} {T : HCTree n} (hv : IndexedTree.ValidTree it T)
    {mv : InterchangeMove n} {y stay z z' : Fin (2 * n - 1)}
    (hep : moveEndpoints it mv = some (y, stay, z, z')) :
    ∃ T' : HCTree n,
      HCInterchange T T' ∧
      IndexedTree.ValidTree (applyMoveTree it mv) T' ∧
      mwRevenue w T' = mwRevenue w T +
        ((it.subSize z : ℝ) * cutWeight w (it.subtree stay).leaves (it.subtree z').leaves -
          (it.subSize z' : ℝ) * cutWeight w (it.subtree stay).leaves (it.subtree z).leaves) ∧
      (∀ u : Fin (2 * n - 1), u ≠ mv.nodeX →
        ((applyMoveTree it mv).subtree u).leaves = (it.subtree u).leaves) ∧
      ((applyMoveTree it mv).subtree mv.nodeX).leaves =
        (it.subtree stay).leaves ∪ (it.subtree z').leaves := by
  obtain ⟨hpx, hsub_x, hsub_y, hsz_x, hsz_y, hp_stay, hp_z, hp_z',
    hstay_ne_z, hx_ne_z', hx_ne_y, hstay_ne_x, hz_ne_x, hz'_ne_x,
    hstay_ne_y, hz_ne_y, hz'_ne_y, hstay_ne_z', hz_ne_z',
    hx_ne_root, hz_ne_root, hz'_ne_root⟩ := moveEndpoints_spec hv hep
  let it' := applyMoveTree it mv
  set x := mv.nodeX
  have hit'_def :
      it' =
        { root := it.root
          kind := fun u ↦
            if u = x then .inr (stay, z')
            else if u = y then .inr (x, z)
            else it.kind u
          parent := fun u ↦
            if u = z' then some x
            else if u = z then some y
            else it.parent u
          subSize := fun u ↦
            if u = x then it.subSize stay + it.subSize z'
            else it.subSize u } := by
    simp only [it', applyMoveTree, hep, x]
  have hroot' : it'.root = it.root := by rw [hit'_def]
  have hparent_none' : ∀ u, it'.parent u = none ↔ u = it'.root := by
    intro u
    rw [hit'_def]
    dsimp only
    split_ifs with h1 h2
    · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd (h1.symm.trans h) hz'_ne_root⟩
    · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd (h2.symm.trans h) hz_ne_root⟩
    · exact hv.parent_none_iff u
  have hsubSize_pos' : ∀ u, 0 < it'.subSize u := by
    intro u
    rw [hit'_def]
    dsimp only
    split_ifs
    · exact Nat.add_pos_left (hv.subSize_pos stay) _
    · exact hv.subSize_pos u
  have hkind_leaf' : ∀ u a, it'.kind u = .inl a → it'.subSize u = 1 := by
    intro u a hk
    rw [hit'_def] at hk ⊢
    dsimp only at hk ⊢
    by_cases h1 : u = x
    · simp only [h1, ↓reduceIte] at hk; cases hk
    · by_cases h2 : u = y
      · simp only [h2, hx_ne_y.symm, ↓reduceIte] at hk; cases hk
      · simp only [h1, h2, ↓reduceIte] at hk ⊢
        exact hv.kind_leaf u a hk
  have hkind_node' : ∀ u l r, it'.kind u = .inr (l, r) →
      it'.subSize u = it'.subSize l + it'.subSize r ∧ l ≠ r ∧
        it'.parent l = some u ∧ it'.parent r = some u := by
    intro u l r hk
    rw [hit'_def] at hk ⊢
    dsimp only at hk ⊢
    by_cases h1 : u = x
    · simp only [h1, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp only [h1, ↓reduceIte, hstay_ne_x, hz'_ne_x, hstay_ne_z', hstay_ne_z, hp_stay,
        ne_eq, not_false_eq_true, and_self]
    · by_cases h2 : u = y
      · simp only [h2, hx_ne_y.symm, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        have hsum : it.subSize y = (it.subSize stay + it.subSize z') + it.subSize z := by omega
        simp only [h2, hx_ne_y.symm, ↓reduceIte, hz_ne_x, hsum, hx_ne_z', hz_ne_z', hz_ne_x.symm,
          hpx, ne_eq, not_false_eq_true, and_self]
      · simp only [h1, h2, ↓reduceIte] at hk
        obtain ⟨hsz, hne, hpl, hpr⟩ := hv.kind_node u l r hk
        have hl_ne_x : l ≠ x := by
          intro h; subst h; rw [hpx] at hpl; exact h2 (Option.some.inj hpl).symm
        have hr_ne_x : r ≠ x := by
          intro h; subst h; rw [hpx] at hpr; exact h2 (Option.some.inj hpr).symm
        have hl_ne_z : l ≠ z := by
          intro h; subst h; rw [hp_z] at hpl; exact h1 (Option.some.inj hpl).symm
        have hr_ne_z : r ≠ z := by
          intro h; subst h; rw [hp_z] at hpr; exact h1 (Option.some.inj hpr).symm
        have hl_ne_z' : l ≠ z' := by
          intro h; subst h; rw [hp_z'] at hpl; exact h2 (Option.some.inj hpl).symm
        have hr_ne_z' : r ≠ z' := by
          intro h; subst h; rw [hp_z'] at hpr; exact h2 (Option.some.inj hpr).symm
        simp only [h1, hl_ne_x, hr_ne_x, hl_ne_z, hr_ne_z, hl_ne_z', hr_ne_z', ↓reduceIte,
          hsz, hne, hpl, hpr, ne_eq, not_false_eq_true, and_self]
  have hparent_some' : ∀ v u, it'.parent v = some u →
      ∃ l r, it'.kind u = .inr (l, r) ∧ (v = l ∨ v = r) := by
    intro v u hp
    rw [hit'_def] at hp ⊢
    dsimp only at hp ⊢
    by_cases h1 : v = z'
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hp
      exact ⟨stay, z', by rw [← hp]; simp only [↓reduceIte], Or.inr h1⟩
    · by_cases h2 : v = z
      · simp only [h2, hz_ne_z', ↓reduceIte, Option.some.injEq] at hp
        exact ⟨x, z, by rw [← hp]; simp only [hx_ne_y.symm, ↓reduceIte], Or.inr h2⟩
      · simp only [h1, h2, ↓reduceIte] at hp
        obtain ⟨l, r, hku, hmem⟩ := hv.parent_some v u hp
        by_cases hux : u = x
        · have hv_stay : v = stay := by
            rw [hux] at hku
            have hstay_or : stay = l ∨ stay = r := by
              obtain ⟨l₁, r₁, hkx₁, hs⟩ := hv.parent_some stay x hp_stay
              rw [hku] at hkx₁
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hkx₁
              rcases hkx₁ with ⟨rfl, rfl⟩
              exact hs
            have hz_or : z = l ∨ z = r := by
              obtain ⟨l₁, r₁, hkx₁, hs⟩ := hv.parent_some z x hp_z
              rw [hku] at hkx₁
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hkx₁
              rcases hkx₁ with ⟨rfl, rfl⟩
              exact hs
            rcases hstay_or with hs | hs <;> rcases hz_or with hz | hz
            · exact absurd (hs.trans hz.symm) hstay_ne_z
            · rcases hmem with rfl | rfl
              · exact hs.symm
              · exact absurd hz.symm h2
            · rcases hmem with rfl | rfl
              · exact absurd hz.symm h2
              · exact hs.symm
            · exact absurd (hs.trans hz.symm) hstay_ne_z
          exact ⟨stay, z', by rw [hux]; simp only [↓reduceIte], Or.inl hv_stay⟩
        · by_cases huy : u = y
          · have hv_x : v = x := by
              rw [huy] at hku
              have hx_or : x = l ∨ x = r := by
                obtain ⟨l₁, r₁, hky₁, hs⟩ := hv.parent_some x y hpx
                rw [hku] at hky₁
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hky₁
                rcases hky₁ with ⟨rfl, rfl⟩
                exact hs
              have hz'_or : z' = l ∨ z' = r := by
                obtain ⟨l₁, r₁, hky₁, hs⟩ := hv.parent_some z' y hp_z'
                rw [hku] at hky₁
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hky₁
                rcases hky₁ with ⟨rfl, rfl⟩
                exact hs
              rcases hx_or with hx' | hx' <;> rcases hz'_or with hz' | hz'
              · exact absurd (hx'.trans hz'.symm) hx_ne_z'
              · rcases hmem with rfl | rfl
                · exact hx'.symm
                · exact absurd hz'.symm h1
              · rcases hmem with rfl | rfl
                · exact absurd hz'.symm h1
                · exact hx'.symm
              · exact absurd (hx'.trans hz'.symm) hx_ne_z'
            exact ⟨x, z, by rw [huy]; simp only [hx_ne_y.symm, ↓reduceIte], Or.inl hv_x⟩
          · exact ⟨l, r, by simp only [hux, huy, ↓reduceIte, hku], hmem⟩
  have haux' := IndexedTree.subtreeAux_eq_of_size hsubSize_pos' hkind_leaf'
    (fun v a b h ↦ (hkind_node' v a b h).1)
  have hsub_leaf' : ∀ u a, it'.kind u = .inl a → it'.subtree u = .leaf a := fun u a hk ↦ by
    have hs := hkind_leaf' u a hk
    simp only [IndexedTree.subtree, hs, IndexedTree.subtreeAux, hk]
  have hsub_node' : ∀ u l r, it'.kind u = .inr (l, r) →
      it'.subtree u = .node (it'.subtree l) (it'.subtree r) := fun u l r hk ↦ by
    obtain ⟨hsz, _, _, _⟩ := hkind_node' u l r hk
    have hl := hsubSize_pos' l
    have hr := hsubSize_pos' r
    have hstep : it'.subSize u = (it'.subSize u - 1) + 1 := by omega
    rw [IndexedTree.subtree, hstep]
    simp only [IndexedTree.subtreeAux, hk]
    rw [haux' _ l (by omega), haux' _ r (by omega)]
  -- Step 1: Any node `u ≠ x` that is not an ancestor of `y` has unchanged subtree.
  have hnot_anc :
      ∀ u : Fin (2 * n - 1), u ≠ x → ¬ IndexedTree.IsAncestor it u y →
        it'.subtree u = it.subtree u := by
    intro u
    induction hs : it.subSize u using Nat.strong_induction_on generalizing u with
    | ind s ih =>
      intro hux hny
      have huy : u ≠ y := fun h ↦ hny (h ▸ .refl)
      have hku' : it'.kind u = it.kind u := by simp only [hit'_def, hux, huy, ↓reduceIte]
      cases hku : it.kind u with
      | inl a =>
        rw [hsub_leaf' u a (hku'.trans hku), hv.subtree_leaf hku]
      | inr lr =>
        rcases lr with ⟨l, r⟩
        obtain ⟨hsz, _, hpl, hpr⟩ := hv.kind_node u l r hku
        have hl_pos := hv.subSize_pos l
        have hr_pos := hv.subSize_pos r
        have hl_ne_x : l ≠ x := by
          intro h; subst h; rw [hpx] at hpl; exact huy (Option.some.inj hpl).symm
        have hr_ne_x : r ≠ x := by
          intro h; subst h; rw [hpx] at hpr; exact huy (Option.some.inj hpr).symm
        have hl_ny : ¬ IndexedTree.IsAncestor it l y :=
          fun h ↦ hny ((IndexedTree.IsAncestor.step hpl .refl).trans h)
        have hr_ny : ¬ IndexedTree.IsAncestor it r y :=
          fun h ↦ hny ((IndexedTree.IsAncestor.step hpr .refl).trans h)
        rw [hsub_node' u l r (hku'.trans hku), hv.subtree_node hku,
          ih (it.subSize l) (by omega) l rfl hl_ne_x hl_ny,
          ih (it.subSize r) (by omega) r rfl hr_ne_x hr_ny]
  have hstay_ny : ¬ IndexedTree.IsAncestor it stay y := by
    intro h
    have hle := hv.subSize_le_of_isAncestor h
    have := hv.subSize_pos z; have := hv.subSize_pos z'; omega
  have hz_ny : ¬ IndexedTree.IsAncestor it z y := by
    intro h
    have hle := hv.subSize_le_of_isAncestor h
    have := hv.subSize_pos stay; have := hv.subSize_pos z'; omega
  have hz'_ny : ¬ IndexedTree.IsAncestor it z' y := by
    intro h
    have hle := hv.subSize_le_of_isAncestor h
    have := hv.subSize_pos stay; have := hv.subSize_pos z; omega
  have hsub_stay' : it'.subtree stay = it.subtree stay := hnot_anc stay hstay_ne_x hstay_ny
  have hsub_z' : it'.subtree z = it.subtree z := hnot_anc z hz_ne_x hz_ny
  have hsub_z'' : it'.subtree z' = it.subtree z' := hnot_anc z' hz'_ne_x hz'_ny
  have hsub_x' : it'.subtree x = .node (it.subtree stay) (it.subtree z') := by
    rw [hsub_node' x stay z' (by simp only [hit'_def, ↓reduceIte]), hsub_stay', hsub_z'']
  have hsub_y' : it'.subtree y =
      .node (.node (it.subtree stay) (it.subtree z')) (it.subtree z) := by
    rw [hsub_node' y x z (by simp only [hit'_def, hx_ne_y.symm, ↓reduceIte]), hsub_x', hsub_z']
  have hstep_y : InterchangeStep (it.subtree y) (it'.subtree y) := by
    rw [hsub_y, hsub_x, hsub_y']
    exact .root (it.subtree stay) (it.subtree z) (it.subtree z')
  -- Step 2: Every ancestor `u` of `y` satisfies `InterchangeStep` with the same revenue delta.
  have hanc_step :
      ∀ u : Fin (2 * n - 1), IndexedTree.IsAncestor it u y →
        InterchangeStep (it.subtree u) (it'.subtree u) ∧
          treeMergeRev w n (it'.subtree u) - treeMergeRev w n (it.subtree u) =
            treeMergeRev w n (it'.subtree y) - treeMergeRev w n (it.subtree y) := by
    intro u
    induction hs : it.subSize u using Nat.strong_induction_on generalizing u with
    | ind s ih =>
      intro huy
      by_cases heq : u = y
      · subst heq; exact ⟨hstep_y, rfl⟩
      · have hgt : it.subSize y < it.subSize u := by
          have hle := hv.subSize_le_of_isAncestor huy
          by_contra h
          have hsz_eq : it.subSize y = it.subSize u := by omega
          exact heq (hv.eq_of_isAncestor_and_subSize_eq huy hsz_eq).symm
        have hux : u ≠ x := by
          intro h; subst h; have := hv.subSize_pos z'; omega
        have hku' : it'.kind u = it.kind u := by simp only [hit'_def, hux, heq, ↓reduceIte]
        cases hku : it.kind u with
        | inl a =>
          have := hv.kind_leaf u a hku
          have := hv.subSize_pos stay; have := hv.subSize_pos z; have := hv.subSize_pos z'
          omega
        | inr lr =>
          rcases lr with ⟨l, r⟩
          obtain ⟨hsz, hlr_ne, hpl, hpr⟩ := hv.kind_node u l r hku
          have hl_pos := hv.subSize_pos l
          have hr_pos := hv.subSize_pos r
          have hchild_anc :
              IndexedTree.IsAncestor it l y ∨ IndexedTree.IsAncestor it r y := by
            have hstep_anc :
                ∀ a b : Fin (2 * n - 1), IndexedTree.IsAncestor it a b → a ≠ b →
                  ∃ c, it.parent c = some a ∧ IndexedTree.IsAncestor it c b := by
              intro a b hab
              induction hab with
              | refl => intro h; exact absurd rfl h
              | @step v p hp _ ihb =>
                intro hne
                by_cases hap : a = p
                · subst hap; exact ⟨v, hp, .refl⟩
                · obtain ⟨c, hpc, hcp⟩ := ihb hap
                  exact ⟨c, hpc, .step hp hcp⟩
            obtain ⟨c, hpc, hcy⟩ := hstep_anc u y huy heq
            obtain ⟨l', r', hku', hmem⟩ := hv.parent_some c u hpc
            rw [hku] at hku'
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hku'
            rcases hku' with ⟨rfl, rfl⟩
            rcases hmem with rfl | rfl
            · exact Or.inl hcy
            · exact Or.inr hcy
          have hnot_both :
              ¬ (IndexedTree.IsAncestor it l y ∧ IndexedTree.IsAncestor it r y) := by
            rintro ⟨hl, hr⟩
            have huu := hv.subtree_isUniqueLeaf u
            rw [hv.subtree_node hku] at huu
            have hdisj := (UnorderedBTree.isUniqueLeaf_node_iff.mp huu).2.2
            obtain ⟨a, ha⟩ := (it.subtree y).leaves_nonempty
            exact Finset.disjoint_left.mp hdisj
              ((hv.hasSubtree_of_isAncestor hl).leaves_subset ha)
              ((hv.hasSubtree_of_isAncestor hr).leaves_subset ha)
          rw [hsub_node' u l r (hku'.trans hku), hv.subtree_node hku]
          rcases hchild_anc with hly | hry
          · have hrny : ¬ IndexedTree.IsAncestor it r y := fun h ↦ hnot_both ⟨hly, h⟩
            have hr_ne_x : r ≠ x := by
              intro h; subst h; rw [hpx] at hpr; exact heq (Option.some.inj hpr).symm
            obtain ⟨hstep_l, hdiff_l⟩ := ih (it.subSize l) (by omega) l rfl hly
            rw [hnot_anc r hr_ne_x hrny]
            refine ⟨.cong (it.subtree r) hstep_l, ?_⟩
            rw [InterchangeStep.treeMergeRev_cong_sub hw n (it.subtree r) hstep_l, hdiff_l]
          · have hlny : ¬ IndexedTree.IsAncestor it l y := fun h ↦ hnot_both ⟨h, hry⟩
            have hl_ne_x : l ≠ x := by
              intro h; subst h; rw [hpx] at hpl; exact heq (Option.some.inj hpl).symm
            obtain ⟨hstep_r, hdiff_r⟩ := ih (it.subSize r) (by omega) r rfl hry
            rw [hnot_anc l hl_ne_x hlny]
            refine ⟨InterchangeStep.cong_right (it.subtree l) hstep_r, ?_⟩
            rw [UnorderedBTree.node_comm (it.subtree l) (it'.subtree r),
              UnorderedBTree.node_comm (it.subtree l) (it.subtree r),
              InterchangeStep.treeMergeRev_cong_sub hw n (it.subtree l) hstep_r, hdiff_r]
  obtain ⟨hroot_step, hroot_diff⟩ := hanc_step it.root (hv.root_isAncestor y)
  have hroot_step' : InterchangeStep T.toUnorderedBTree (it'.subtree it'.root) := by
    rw [hroot', ← hv.subtree_root]
    exact hroot_step
  let T' : HCTree n := T.ofInterchange hroot_step'
  have hvalid' : IndexedTree.ValidTree it' T' :=
    { parent_none_iff := hparent_none'
      subSize_pos := hsubSize_pos'
      kind_leaf := hkind_leaf'
      kind_node := hkind_node'
      parent_some := hparent_some'
      subtree_root := (HCTree.ofInterchange_toUnorderedBTree T hroot_step').symm }
  have hgain_eq :
      (it.subSize z : ℝ) * cutWeight w (it.subtree stay).leaves (it.subtree z').leaves -
        (it.subSize z' : ℝ) * cutWeight w (it.subtree stay).leaves (it.subtree z).leaves =
      treeMergeRev w n (it'.subtree y) - treeMergeRev w n (it.subtree y) := by
    have hyu : (UnorderedBTree.node (.node (it.subtree stay) (it.subtree z))
        (it.subtree z')).IsUniqueLeaf := by
      rw [← hsub_x, ← hsub_y]
      exact hv.subtree_isUniqueLeaf y
    have hsub_rev := InterchangeStep.treeMergeRev_root_sub hw n hyu
    rw [hsub_y', hsub_y, hsub_x, hsub_rev, hv.subSize_eq_leafCount, hv.subSize_eq_leafCount]
  refine ⟨T', (hcInterchange_iff T T').mpr ?_, hvalid', ?_, ?_, ?_⟩
  · rw [HCTree.ofInterchange_toUnorderedBTree]
    exact hroot_step'
  · rw [mwRevenue_eq_treeMergeRev hw T', mwRevenue_eq_treeMergeRev hw T,
      HCTree.ofInterchange_toUnorderedBTree, hroot', ← hv.subtree_root, hgain_eq]
    linarith
  · intro u hux
    by_cases hanc : IndexedTree.IsAncestor it u y
    · exact (hanc_step u hanc).1.leaves_eq.symm
    · rw [hnot_anc u hux hanc]
  · rw [hsub_x', UnorderedBTree.leaves_node]

end Papers.arxiv_2405_15983
