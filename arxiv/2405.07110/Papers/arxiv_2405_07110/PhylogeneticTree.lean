module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2405_07110.TreeRepresentation

import Mathlib.Data.Finset.Image

/-!
# Rooted Binary Phylogenetic Trees, Encoding, and Decoding

This module formalizes rooted binary phylogenetic trees, the
labeling taxon sequence, the Tree Encoding Algorithm, and leaf-preserving
isomorphism of Chauve, Colijn, and Zhang,
*A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`):

1. **Rooted binary phylogenetic trees**: `PhylogeneticTree n` models a rooted directed binary
   tree on `n` taxa (`{1, ..., n}`, represented by leaves `0, ..., n - 1` and non-leaf nodes
   `n, ..., 2 * n - 1`), with clades `clade`, minimum descendant taxa `minTaxon`, internal node
   labels `nodeLabel`, labeling taxon sequences `lts`, and leaf-preserving isomorphism `Iso`.
2. **Tree Encoding Algorithm**: `PhylogeneticTree.encodeVec` implements Steps 1–4 of the
   encoding procedure (`results.tex`).
3. **Taxa relabeling**: `relabelTaxa` permutes taxa by `σ : Equiv.Perm (Fin n)` (`Remark 3`).

## Main declarations

- `PhylogeneticTree`: rooted binary phylogenetic tree on `n` taxa.
- `PhylogeneticTree.clade`, `PhylogeneticTree.minTaxon`, `PhylogeneticTree.nodeLabel`,
  `PhylogeneticTree.ltsPath`, `PhylogeneticTree.lts`: clades, labels, and LTS paths.
- `PhylogeneticTree.encodeVec`: vector produced by the Tree Encoding Algorithm.
- `PhylogeneticTree.Iso`, `PhylogeneticTree.relabelTaxa`: leaf-preserving isomorphism and
  taxa permutation.

## Source correspondence

- `preliminaries.tex`:
  `PhylogeneticTree`, `clade`, `minTaxon`.
- `results.tex`:
  - `\label{def:LTS}`: `PhylogeneticTree.ltsPath`, `PhylogeneticTree.lts`.
  - Tree Encoding Algorithm & Remark 3: `PhylogeneticTree.encodeVec`,
    `PhylogeneticTree.relabelTaxa`.

## Formalization Notes

None (note: in `results.tex` line 55, `\ell(u) = \max_{v \in c(u)} \min(u)` has a variable typo
for `\min(v)`, as confirmed by `results.tex` line 346 and Figure 1; `nodeLabel` uses `\min(v)`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 1. Rooted Binary Phylogenetic Trees -/

section PhylogeneticTreeDef

/-- A rooted binary phylogenetic tree on `n` taxa (`preliminaries.tex`, Section 2):
- vertices are `Fin (2 * n)`, where `0, ..., n - 1` are leaves labeled by taxa `1, ..., n` and
  `n, ..., 2 * n - 1` are non-leaf nodes (one root of outdegree `1` and `n - 1` internal nodes
  of outdegree `2`);
- every non-root vertex has indegree `1` with parent `parent u`, and `depth` witnesses
  acyclicity. -/
structure PhylogeneticTree (n : ℕ) where
  /-- The unique root node (of indegree `0` and outdegree `1`). -/
  root : Fin (2 * n)
  /-- Parent map (`parent u` is the unique parent of `u` for `u ≠ root`). -/
  parent : Fin (2 * n) → Fin (2 * n)
  /-- Acyclicity depth witness (`depth root = 0`, `depth (parent u) < depth u` for `u ≠ root`). -/
  depth : Fin (2 * n) → ℕ
  /-- The root is a non-leaf vertex. -/
  root_nonleaf : n ≤ root.val
  /-- Parent of `root` is `root` (totalization convention). -/
  parent_root : parent root = root
  /-- Depth of the root is `0`. -/
  depth_root : depth root = 0
  /-- Depth is bounded by the vertex count `2 * n`. -/
  depth_lt : ∀ u, depth u < 2 * n
  /-- Every non-root node lies strictly deeper than its parent. -/
  depth_parent_lt : ∀ u, u ≠ root → depth (parent u) < depth u
  /-- Every non-root node has a non-leaf parent. -/
  parent_nonleaf : ∀ u, u ≠ root → n ≤ (parent u).val
  /-- The root has outdegree `1`. -/
  root_outdeg_one : ∃! c, c ≠ root ∧ parent c = root
  /-- Every internal node (`n ≤ u.val` and `u ≠ root`) has outdegree `2`. -/
  internal_outdeg_two : ∀ u, n ≤ u.val → u ≠ root →
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ c₂ ≠ root ∧
      ∀ c, c ≠ root → (parent c = u ↔ c = c₁ ∨ c = c₂)

namespace PhylogeneticTree

theorem pos_of_nonempty {n : ℕ} (T : PhylogeneticTree n) : 1 ≤ n := by
  have hr := T.root.isLt
  have hnl := T.root_nonleaf
  omega

/-- Directed edge set `E(T) = {(parent u, u) | u ≠ root}` of `T`. -/
def edgeSet {n : ℕ} (T : PhylogeneticTree n) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  (Finset.univ.erase T.root).image (fun u ↦ (T.parent u, u))

/-- Set `c(u)` of children of `u` in `T`. -/
def children {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun c ↦ c ≠ T.root ∧ T.parent c = u)

theorem mem_children_iff {n : ℕ} (T : PhylogeneticTree n) {u c : Fin (2 * n)} :
    c ∈ T.children u ↔ c ≠ T.root ∧ T.parent c = u := by
  simp [children]

theorem children_leaf_eq_empty {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : u.val < n) : T.children u = ∅ := by
  ext c
  simp only [mem_children_iff, Finset.notMem_empty, iff_false, not_and]
  intro hc hpar
  have hnl := T.parent_nonleaf c hc
  rw [hpar] at hnl
  omega

/-- Ancestor relation (`u` is above `v` in `T`, i.e. there is a directed path from `u` to `v`). -/
inductive IsAncestor {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : Fin (2 * n) → Prop
  | refl : T.IsAncestor u u
  | parent {v : Fin (2 * n)} (hv : v ≠ T.root) (h : T.IsAncestor u (T.parent v)) :
      T.IsAncestor u v

theorem isAncestor_parent_of_ne_root {n : ℕ} (T : PhylogeneticTree n) {v : Fin (2 * n)}
    (hv : v ≠ T.root) : T.IsAncestor (T.parent v) v :=
  IsAncestor.parent hv IsAncestor.refl

theorem isAncestor_trans {n : ℕ} (T : PhylogeneticTree n) {u v w : Fin (2 * n)}
    (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w := by
  induction hvw with
  | refl => exact huv
  | parent hv _ ih => exact IsAncestor.parent hv ih

theorem isAncestor_depth_le {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (h : T.IsAncestor u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact le_rfl
  | @parent w hw _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (T.depth_parent_lt w hw))

theorem isAncestor_antisymm {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) : u = v := by
  have hd1 := T.isAncestor_depth_le huv
  have hd2 := T.isAncestor_depth_le hvu
  cases huv with
  | refl => rfl
  | parent hv hp =>
    have hlt := T.depth_parent_lt v hv
    have hle := T.isAncestor_depth_le hp
    omega

theorem root_isAncestor {n : ℕ} (T : PhylogeneticTree n) (v : Fin (2 * n)) :
    T.IsAncestor T.root v := by
  have hbd : ∀ k (w : Fin (2 * n)), T.depth w ≤ k → T.IsAncestor T.root w := by
    intro k
    induction k with
    | zero =>
      intro w hw0
      by_cases hw : w = T.root
      · subst hw; exact IsAncestor.refl
      · have hltw := T.depth_parent_lt w hw; omega
    | succ k' ihk =>
      intro w hwk
      by_cases hw : w = T.root
      · subst hw; exact IsAncestor.refl
      · have hltw := T.depth_parent_lt w hw
        exact IsAncestor.parent hw (ihk (T.parent w) (by omega))
  exact hbd (T.depth v) v le_rfl

/-- The clade `L(u) ⊆ Fin n` of leaf taxa below `u` in `T`. -/
noncomputable def clade {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n ↦ T.IsAncestor u ⟨i.val, by omega⟩)

theorem mem_clade_iff {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)} {i : Fin n} :
    i ∈ T.clade u ↔ T.IsAncestor u ⟨i.val, by omega⟩ := by
  classical
  simp [clade]

theorem clade_subset_of_isAncestor {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (h : T.IsAncestor u v) : T.clade v ⊆ T.clade u := by
  intro i hi
  rw [mem_clade_iff] at hi ⊢
  exact T.isAncestor_trans h hi

theorem eq_of_isAncestor_of_leaf {n : ℕ} (T : PhylogeneticTree n) {u v : Fin (2 * n)}
    (hu : u.val < n) (h : T.IsAncestor u v) : u = v := by
  induction h with
  | refl => rfl
  | @parent w hw _ ih =>
    have hnl := T.parent_nonleaf w hw
    rw [← ih] at hnl
    omega

theorem clade_leaf {n : ℕ} (T : PhylogeneticTree n) (i : Fin n) :
    T.clade ⟨i.val, by omega⟩ = {i} := by
  ext j
  simp only [mem_clade_iff, Finset.mem_singleton]
  constructor
  · intro h
    have heq := T.eq_of_isAncestor_of_leaf i.isLt h
    exact Fin.ext (Fin.mk.inj heq).symm
  · rintro rfl
    exact IsAncestor.refl

theorem depth_le_two_mul {n : ℕ} (T : PhylogeneticTree n) (w : Fin (2 * n)) :
    T.depth w ≤ 2 * n :=
  Nat.le_of_lt (T.depth_lt w)

theorem clade_nonempty {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    (T.clade u).Nonempty := by
  by_cases hu : u.val < n
  · refine ⟨⟨u.val, hu⟩, ?_⟩
    rw [mem_clade_iff]
    exact IsAncestor.refl
  · have hpos := T.pos_of_nonempty
    by_cases hroot : u = T.root
    · subst hroot
      refine ⟨⟨0, hpos⟩, ?_⟩
      rw [mem_clade_iff]
      exact T.root_isAncestor _
    · obtain ⟨c₁, _, _, hc₁r, _, hc⟩ := T.internal_outdeg_two u (by omega) hroot
      have hpar : T.parent c₁ = u := (hc c₁ hc₁r).mpr (Or.inl rfl)
      obtain ⟨i, hi⟩ := T.clade_nonempty c₁
      refine ⟨i, T.clade_subset_of_isAncestor ?_ hi⟩
      rw [← hpar]
      exact T.isAncestor_parent_of_ne_root hc₁r
termination_by 2 * n - T.depth u
decreasing_by
  have hlt := T.depth_parent_lt c₁ hc₁r
  rw [hpar] at hlt
  have hle := T.depth_le_two_mul c₁
  omega

/-- Smallest taxon `min(u) ∈ {1, ..., n}` in the clade `L(u)` (`preliminaries.tex` line 22). -/
noncomputable def minTaxon {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : ℕ :=
  ((T.clade u).min' (T.clade_nonempty u)).val + 1

theorem one_le_minTaxon {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    1 ≤ T.minTaxon u := by
  dsimp [minTaxon]; omega

theorem minTaxon_le_n {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.minTaxon u ≤ n := by
  dsimp [minTaxon]
  exact ((T.clade u).min' (T.clade_nonempty u)).isLt

theorem minTaxon_leaf {n : ℕ} (T : PhylogeneticTree n) (i : Fin n) :
    T.minTaxon ⟨i.val, by omega⟩ = i.val + 1 := by
  simp [minTaxon, clade_leaf]

/-- Label `ℓ(u) = max_{v ∈ c(u)} min(v)` of a non-leaf node `u` (`results.tex` line 55, 346). -/
noncomputable def nodeLabel {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : ℕ :=
  if h : (T.children u).Nonempty then
    ((T.children u).image T.minTaxon).max' (h.image T.minTaxon)
  else 0

theorem children_nonempty_of_nonleaf {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : (T.children u).Nonempty := by
  by_cases hroot : u = T.root
  · subst hroot
    obtain ⟨c, hc, _⟩ := T.root_outdeg_one
    exact ⟨c, (T.mem_children_iff).mpr hc⟩
  · obtain ⟨c₁, _, _, hc₁r, _, hc⟩ := T.internal_outdeg_two u hu hroot
    exact ⟨c₁, (T.mem_children_iff).mpr ⟨hc₁r, (hc c₁ hc₁r).mpr (Or.inl rfl)⟩⟩

/-- Child of `u` realizing `minTaxon` (used to trace paths downward to a leaf). -/
noncomputable def minChild {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) : Fin (2 * n) :=
  if h : (T.children u).Nonempty then
    Classical.choose ((Finset.mem_image).mp
      (Finset.min'_mem ((T.children u).image T.minTaxon) (h.image T.minTaxon)))
  else u

theorem minChild_mem_children {n : ℕ} (T : PhylogeneticTree n) {u : Fin (2 * n)}
    (h : (T.children u).Nonempty) : T.minChild u ∈ T.children u := by
  dsimp [minChild]
  split_ifs
  exact (Classical.choose_spec ((Finset.mem_image).mp
    (Finset.min'_mem ((T.children u).image T.minTaxon) (h.image T.minTaxon)))).1

/-- Directed path from a node `u` downward along minimum-taxon children to a leaf. -/
noncomputable def minDescPath {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    List (Fin (2 * n)) :=
  if _h : (T.children u).Nonempty then
    u :: T.minDescPath (T.minChild u)
  else [u]
termination_by 2 * n - T.depth u
decreasing_by
  have hmem := T.minChild_mem_children _h
  rw [mem_children_iff] at hmem
  have hlt := T.depth_parent_lt (T.minChild u) hmem.1
  rw [hmem.2] at hlt
  have hle := T.depth_le_two_mul (T.minChild u)
  omega

/-- Non-leaf node labeled `i` (`1 ≤ i ≤ n`), defaulting to `T.root` if none exists. -/
noncomputable def nodeOfLabel {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) : Fin (2 * n) :=
  if h : ∃ u : Fin (2 * n), n ≤ u.val ∧ T.nodeLabel u = i then
    Classical.choose h
  else T.root

/-- Directed path `P_i = (u_1, ..., u_k)` from the non-leaf node labeled `i` to leaf `i`
(`results.tex` line 57). -/
noncomputable def ltsPath {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) : List (Fin (2 * n)) :=
  let u := T.nodeOfLabel i
  if _h : (T.children u).Nonempty then
    let c := if hi : ∃ w ∈ T.children u,
        i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1) then
      Classical.choose hi
    else T.minChild u
    u :: T.minDescPath c
  else [u]

/-- Labeling taxon sequence `v(P_i) = (ℓ(u_2), ..., ℓ(u_{k-1}))`
(`Definition 2`). -/
noncomputable def lts {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) : List ℕ :=
  ((T.ltsPath i).tail.dropLast).map T.nodeLabel

/-- Vector produced by Step 4 of the Tree Encoding Algorithm (`results.tex` line 60):
`(1, v(P_1), 1, v(P_2), 2, ..., v(P_n), n)`. -/
noncomputable def encodeVec {n : ℕ} (T : PhylogeneticTree n) : List ℕ :=
  1 :: (List.range' 1 n).flatMap (fun i ↦ T.lts i ++ [i])

theorem minTaxon_def {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.minTaxon u = ((T.clade u).min' (T.clade_nonempty u)).val + 1 := rfl

theorem nodeLabel_def {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.nodeLabel u = if h : (T.children u).Nonempty then
      ((T.children u).image T.minTaxon).max' (h.image T.minTaxon)
    else 0 := rfl

theorem minChild_def {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.minChild u = if h : (T.children u).Nonempty then
      Classical.choose ((Finset.mem_image).mp
        (Finset.min'_mem ((T.children u).image T.minTaxon) (h.image T.minTaxon)))
    else u := rfl

theorem minDescPath_def {n : ℕ} (T : PhylogeneticTree n) (u : Fin (2 * n)) :
    T.minDescPath u = if _h : (T.children u).Nonempty then
      u :: T.minDescPath (T.minChild u)
    else [u] := by rw [minDescPath]

theorem nodeOfLabel_def {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.nodeOfLabel i = if h : ∃ u : Fin (2 * n), n ≤ u.val ∧ T.nodeLabel u = i then
      Classical.choose h
    else T.root := rfl

theorem ltsPath_def {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.ltsPath i = let u := T.nodeOfLabel i
      if _h : (T.children u).Nonempty then
        let c := if hi : ∃ w ∈ T.children u,
            i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1) then
          Classical.choose hi
        else T.minChild u
        u :: T.minDescPath c
      else [u] := rfl

theorem lts_def {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.lts i = ((T.ltsPath i).tail.dropLast).map T.nodeLabel := rfl

theorem encodeVec_def {n : ℕ} (T : PhylogeneticTree n) :
    T.encodeVec = 1 :: (List.range' 1 n).flatMap (fun i ↦ T.lts i ++ [i]) := rfl

/-- Leaf-preserving isomorphism between two rooted binary phylogenetic trees on `n` taxa. -/
def Iso {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : Prop :=
  ∃ φ : Fin (2 * n) ≃ Fin (2 * n),
    (∀ i : Fin n, φ ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩) ∧
    φ T₁.root = T₂.root ∧
    ∀ u, u ≠ T₁.root → φ (T₁.parent u) = T₂.parent (φ u)

theorem Iso.refl {n : ℕ} (T : PhylogeneticTree n) : Iso T T :=
  ⟨Equiv.refl _, fun _ ↦ rfl, rfl, fun _ _ ↦ rfl⟩

theorem Iso.symm {n : ℕ} {T₁ T₂ : PhylogeneticTree n} (h : Iso T₁ T₂) : Iso T₂ T₁ := by
  obtain ⟨φ, hleaf, hroot, hpar⟩ := h
  refine ⟨φ.symm, ?_, ?_, ?_⟩
  · intro i
    rw [Equiv.symm_apply_eq]
    exact (hleaf i).symm
  · rw [Equiv.symm_apply_eq]
    exact hroot.symm
  · intro u hu
    rw [Equiv.symm_apply_eq]
    have hne : φ.symm u ≠ T₁.root := fun heq ↦ hu (by rw [← hroot, ← heq, Equiv.apply_symm_apply])
    rw [hpar (φ.symm u) hne, Equiv.apply_symm_apply]

theorem Iso.trans {n : ℕ} {T₁ T₂ T₃ : PhylogeneticTree n} (h12 : Iso T₁ T₂) (h23 : Iso T₂ T₃) :
    Iso T₁ T₃ := by
  obtain ⟨φ₁, hl₁, hr₁, hp₁⟩ := h12
  obtain ⟨φ₂, hl₂, hr₂, hp₂⟩ := h23
  refine ⟨φ₁.trans φ₂, ?_, ?_, ?_⟩
  · intro i; simp [hl₁ i, hl₂ i]
  · simp [hr₁, hr₂]
  · intro u hu
    have hne : φ₁ u ≠ T₂.root := fun heq ↦ hu (φ₁.injective (heq.trans hr₁.symm))
    simp [hp₁ u hu, hp₂ (φ₁ u) hne]

/-- Setoid of leaf-preserving tree isomorphism on `PhylogeneticTree n`. -/
def isoSetoid (n : ℕ) : Setoid (PhylogeneticTree n) where
  r := Iso
  iseqv := ⟨Iso.refl, Iso.symm, Iso.trans⟩

/-- Vertex permutation extending a leaf permutation `σ : Equiv.Perm (Fin n)` to `Fin (2 * n)`
by fixing all non-leaf vertices `n, ..., 2 * n - 1`. -/
def permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun u := if h : u.val < n then ⟨(σ ⟨u.val, h⟩).val, by omega⟩ else u
  invFun u := if h : u.val < n then ⟨(σ.symm ⟨u.val, h⟩).val, by omega⟩ else u
  left_inv u := by
    dsimp only
    split_ifs with h1 h2
    · ext; simp
    · exfalso; exact h2 (σ ⟨u.val, h1⟩).isLt
    · rfl
  right_inv u := by
    dsimp only
    split_ifs with h1 h2
    · ext; simp
    · exfalso; exact h2 (σ.symm ⟨u.val, h1⟩).isLt
    · rfl

@[simp]
theorem permVertex_apply_nonleaf {n : ℕ} (σ : Equiv.Perm (Fin n)) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : permVertex σ u = u := by
  dsimp [permVertex]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem permVertex_symm_apply_nonleaf {n : ℕ} (σ : Equiv.Perm (Fin n)) {u : Fin (2 * n)}
    (hu : n ≤ u.val) : (permVertex σ).symm u = u := by
  dsimp [permVertex]
  split_ifs with h
  · omega
  · rfl

/-- Relabel the `n` taxa of `T` along a permutation `σ : Equiv.Perm (Fin n)` (`Remark 3`). -/
def relabelTaxa {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : PhylogeneticTree n) :
    PhylogeneticTree n where
  root := T.root
  parent u := permVertex σ (T.parent ((permVertex σ).symm u))
  depth u := T.depth ((permVertex σ).symm u)
  root_nonleaf := T.root_nonleaf
  parent_root := by
    rw [permVertex_symm_apply_nonleaf σ T.root_nonleaf, T.parent_root,
      permVertex_apply_nonleaf σ T.root_nonleaf]
  depth_root := by
    rw [permVertex_symm_apply_nonleaf σ T.root_nonleaf, T.depth_root]
  depth_lt u := T.depth_lt _
  depth_parent_lt u hu := by
    have hfix := permVertex_symm_apply_nonleaf σ T.root_nonleaf
    have hne : (permVertex σ).symm u ≠ T.root :=
      fun h ↦ hu ((permVertex σ).symm.injective (h.trans hfix.symm))
    rw [Equiv.symm_apply_apply]
    exact T.depth_parent_lt _ hne
  parent_nonleaf u hu := by
    have hfix := permVertex_symm_apply_nonleaf σ T.root_nonleaf
    have hne : (permVertex σ).symm u ≠ T.root :=
      fun h ↦ hu ((permVertex σ).symm.injective (h.trans hfix.symm))
    have hnl := T.parent_nonleaf _ hne
    rw [permVertex_apply_nonleaf σ hnl]
    exact hnl
  root_outdeg_one := by
    have hfix := permVertex_symm_apply_nonleaf σ T.root_nonleaf
    have hfix' := permVertex_apply_nonleaf σ T.root_nonleaf
    obtain ⟨c, hc, huniq⟩ := T.root_outdeg_one
    refine ⟨permVertex σ c, ?_, ?_⟩
    · refine ⟨fun h ↦ hc.1 ((permVertex σ).injective (h.trans hfix'.symm)), ?_⟩
      rw [Equiv.symm_apply_apply, hc.2, hfix']
    · intro y hy
      have hy' : (permVertex σ).symm y ≠ T.root :=
        fun h ↦ hy.1 ((permVertex σ).symm.injective (h.trans hfix.symm))
      have hpar' : T.parent ((permVertex σ).symm y) = T.root :=
        (permVertex σ).injective (hy.2.trans hfix'.symm)
      have heq := huniq ((permVertex σ).symm y) ⟨hy', hpar'⟩
      rw [← heq, Equiv.apply_symm_apply]
  internal_outdeg_two u hu hroot := by
    have hfix := permVertex_symm_apply_nonleaf σ T.root_nonleaf
    have hfix' := permVertex_apply_nonleaf σ T.root_nonleaf
    have hfixu' := permVertex_apply_nonleaf σ hu
    obtain ⟨c₁, c₂, hne12, hc₁r, hc₂r, hc⟩ := T.internal_outdeg_two u hu hroot
    refine ⟨permVertex σ c₁, permVertex σ c₂,
      (permVertex σ).injective.ne hne12,
      fun h ↦ hc₁r ((permVertex σ).injective (h.trans hfix'.symm)),
      fun h ↦ hc₂r ((permVertex σ).injective (h.trans hfix'.symm)),
      ?_⟩
    intro c hcr
    have hcr' : (permVertex σ).symm c ≠ T.root :=
      fun h ↦ hcr ((permVertex σ).symm.injective (h.trans hfix.symm))
    constructor
    · intro hp
      have hp' : T.parent ((permVertex σ).symm c) = u :=
        (permVertex σ).injective (hp.trans hfixu'.symm)
      rcases (hc ((permVertex σ).symm c) hcr').mp hp' with h1 | h2
      · left; rw [← h1, Equiv.apply_symm_apply]
      · right; rw [← h2, Equiv.apply_symm_apply]
    · rintro (rfl | rfl)
      · rw [Equiv.symm_apply_apply, (hc c₁ hc₁r).mpr (Or.inl rfl), hfixu']
      · rw [Equiv.symm_apply_apply, (hc c₂ hc₂r).mpr (Or.inr rfl), hfixu']

end PhylogeneticTree

end PhylogeneticTreeDef

end Papers.arxiv_2405_07110
