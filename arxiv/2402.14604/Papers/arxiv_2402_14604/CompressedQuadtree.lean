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

public import Papers.arxiv_2402_14604.ZOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compressed Quadtrees and Cell Queries (`arXiv:2402.14604`, Section 5)

This module defines `CompressedQuadtree D` (`main.tex:822-865`), classifies its ordinary,
compressed, and leaf nodes, proves the exact partition into discrete regions $V(\nu)$ and
geometric cover by leaf boxes $\mathcal{C}_x(\nu)$ and compressed regions $\mathrm{rg}(\nu)$,
and implements $O(\log |\mathcal{T}|)$ cell queries $c^+$ (`cellQueryUpperM`), $c^-$
(`cellQueryLowerM`), and subtree point-emptiness queries (`subtreePointsNonemptyM`) in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-- A compressed quadtree (`main.tex:822-865`) storing a finite subset `points` of `subtree(root)`.
`skeleton` is the LCA-closure of `{root} ∪ points` (`≤ 2 * points.card + 1` nodes); `nodes` adds
the `2^{D-1}` children of every ordinary node so that leaf cells and compressed regions partition
`subtree(root)` exactly. -/
structure CompressedQuadtree (D : ℕ) where
  /-- Root cell of the quadtree. -/
  root : DiscPoint D
  /-- Stored finite point set `Q ⊆ subtree(root)`. -/
  points : Finset (DiscPoint D)
  /-- Every stored point lies in `subtree(root)`. -/
  points_sub : ∀ p ∈ points, DiscPoint.IsAncestorOrEq root p
  /-- LCA-closed essential backbone `{root} ∪ Q ∪ {LCA(a, b) | a, b ∈ Q}`. -/
  skeleton : Finset (DiscPoint D)
  /-- Full node set (`skeleton` plus all children of ordinary nodes). -/
  nodes : Finset (DiscPoint D)
  /-- `root` lies in `skeleton`. -/
  root_mem_skeleton : root ∈ skeleton
  /-- Every point of `Q` lies in `skeleton`. -/
  points_subset_skeleton : points ⊆ skeleton
  /-- Every node of `skeleton` lies in `subtree(root)`. -/
  skeleton_sub : ∀ ν ∈ skeleton, DiscPoint.IsAncestorOrEq root ν
  /-- `skeleton` is closed under pairwise LCAs. -/
  skeleton_lca_closed : ∀ a ∈ skeleton, ∀ b ∈ skeleton, ∀ c, cellLCA a b = some c → c ∈ skeleton
  /-- Every strict descendant in `skeleton` has a witness in `points`. -/
  skeleton_nonempty_of_ne_root :
    ∀ ν ∈ skeleton, ν ≠ root → ∃ p ∈ points, DiscPoint.IsAncestorOrEq ν p
  /-- Size bound on the essential backbone `|skeleton| ≤ 2 * |points| + 1`. -/
  skeleton_card_le : skeleton.card ≤ 2 * points.card + 1
  /-- `nodes` equals `skeleton` union all children of ordinary nodes. -/
  nodes_eq :
    nodes = skeleton ∪
      (skeleton.filter fun ν =>
        2 ≤ (ν.childrenFinset.filter fun ch =>
          ∃ x ∈ skeleton, DiscPoint.IsAncestorOrEq ch x).card).biUnion
        DiscPoint.childrenFinset
  /-- Z-order sorted array of all `nodes` (for `O(log |nodes|)` cell queries). -/
  sortedNodes : Array (ZOrderKey D)
  /-- `sortedNodes` is strictly increasing in Z-order. -/
  sortedNodes_strict : List.Pairwise (· < ·) sortedNodes.toList
  /-- `sortedNodes` contains exactly the elements of `nodes`. -/
  sortedNodes_mem : ∀ x : ZOrderKey D, x ∈ sortedNodes.toList ↔ x.pt ∈ nodes
  /-- Z-order sorted array of `points` (for `O(log n)` subtree emptiness checks). -/
  sortedPoints : Array (ZOrderKey D)
  /-- `sortedPoints` is strictly increasing in Z-order. -/
  sortedPoints_strict : List.Pairwise (· < ·) sortedPoints.toList
  /-- `sortedPoints` contains exactly the elements of `points`. -/
  sortedPoints_mem : ∀ x : ZOrderKey D, x ∈ sortedPoints.toList ↔ x.pt ∈ points

namespace CompressedQuadtree

/-- Number of non-empty geometric children of `ν` containing at least one node of `T.skeleton`. -/
def nonEmptyChildCount {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) : ℕ :=
  (ν.childrenFinset.filter fun ch => ∃ x ∈ T.skeleton, DiscPoint.IsAncestorOrEq ch x).card

theorem nonEmptyChildCount_eq {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    T.nonEmptyChildCount ν =
      (ν.childrenFinset.filter fun ch => ∃ x ∈ T.skeleton, DiscPoint.IsAncestorOrEq ch x).card := by
  rfl

/-- `ν` is an **ordinary node** of `T`: in `T.nodes` with `≥ 2` non-empty children. -/
def IsOrdinary {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) : Prop :=
  ν ∈ T.nodes ∧ 2 ≤ T.nonEmptyChildCount ν

/-- `ν` is a **compressed node** of `T`: in `T.nodes` with exactly `1` non-empty child. -/
def IsCompressed {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) : Prop :=
  ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 1

/-- `ν` is a **leaf node** of `T`: in `T.nodes` with `0` non-empty children. -/
def IsLeaf {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) : Prop :=
  ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 0

theorem isOrdinary_iff {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    T.IsOrdinary ν ↔ ν ∈ T.nodes ∧ 2 ≤ T.nonEmptyChildCount ν := by rfl

theorem isCompressed_iff {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    T.IsCompressed ν ↔ ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 1 := by rfl

theorem isLeaf_iff {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    T.IsLeaf ν ↔ ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 0 := by rfl

instance instDecidableIsOrdinary {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    Decidable (T.IsOrdinary ν) :=
  inferInstanceAs (Decidable (ν ∈ T.nodes ∧ 2 ≤ T.nonEmptyChildCount ν))

instance instDecidableIsCompressed {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    Decidable (T.IsCompressed ν) :=
  inferInstanceAs (Decidable (ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 1))

instance instDecidableIsLeaf {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    Decidable (T.IsLeaf ν) :=
  inferInstanceAs (Decidable (ν ∈ T.nodes ∧ T.nonEmptyChildCount ν = 0))

theorem skeleton_subset_nodes {D : ℕ} (T : CompressedQuadtree D) : T.skeleton ⊆ T.nodes := by
  rw [T.nodes_eq]; exact Finset.subset_union_left

theorem root_mem_nodes {D : ℕ} (T : CompressedQuadtree D) : T.root ∈ T.nodes :=
  T.skeleton_subset_nodes T.root_mem_skeleton

theorem points_subset_nodes {D : ℕ} (T : CompressedQuadtree D) : T.points ⊆ T.nodes :=
  T.points_subset_skeleton.trans T.skeleton_subset_nodes

theorem nodes_sub {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D} (hν : ν ∈ T.nodes) :
    DiscPoint.IsAncestorOrEq T.root ν := by
  rw [T.nodes_eq, Finset.mem_union] at hν
  rcases hν with hs | hch
  · exact T.skeleton_sub ν hs
  · rw [Finset.mem_biUnion] at hch
    obtain ⟨μ, hμ, hmem⟩ := hch
    rw [Finset.mem_filter] at hμ
    have hpar : ν.parent = μ := DiscPoint.isChild_iff.mp (DiscPoint.mem_childrenFinset_iff.mp hmem)
    exact (T.skeleton_sub μ hμ.1).trans (hpar ▸ DiscPoint.isAncestorOrEq_of_parent ν)

private theorem ancestor_of_common_desc {D : ℕ} {c a b : DiscPoint D}
    (ha : DiscPoint.IsAncestorOrEq a c) (hb : DiscPoint.IsAncestorOrEq b c)
    (hle : a.level ≤ b.level) : DiscPoint.IsAncestorOrEq b a := by
  obtain ⟨ha_lev, ha_eq⟩ := DiscPoint.isAncestorOrEq_iff.mp ha
  obtain ⟨hb_lev, hb_eq⟩ := DiscPoint.isAncestorOrEq_iff.mp hb
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨hle, ?_⟩
  have hsum : (a.level - c.level).toNat + (b.level - a.level).toNat =
      (b.level - c.level).toNat := by omega
  rw [← hsum, DiscPoint.ancestor_add, ha_eq] at hb_eq
  exact hb_eq

private theorem isAncestor_of_common_desc {D : ℕ} {c a b : DiscPoint D}
    (ha : DiscPoint.IsAncestorOrEq a c) (hb : DiscPoint.IsAncestorOrEq b c)
    (hlt : a.level < b.level) : DiscPoint.IsAncestor b a :=
  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
    (ancestor_of_common_desc ha hb hlt.le)).resolve_left (fun h => by subst h; omega)

/-- Any node with `≥ 2` non-empty children is the LCA of two skeleton nodes, hence in `skeleton`. -/
theorem mem_skeleton_of_two_le_nonEmptyChildCount {D : ℕ} (T : CompressedQuadtree D)
    {ν : DiscPoint D} (h2 : 2 ≤ T.nonEmptyChildCount ν) : ν ∈ T.skeleton := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.nonEmptyChildCount ν)
  rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff] at hc₁ hc₂
  obtain ⟨hp₁, x₁, hx₁, hanc₁⟩ := hc₁
  obtain ⟨hp₂, x₂, hx₂, hanc₂⟩ := hc₂
  have hνx₁ : DiscPoint.IsAncestorOrEq ν x₁ :=
    (hp₁ ▸ DiscPoint.isAncestorOrEq_of_parent c₁).trans hanc₁
  have hνx₂ : DiscPoint.IsAncestorOrEq ν x₂ :=
    (hp₂ ▸ DiscPoint.isAncestorOrEq_of_parent c₂).trans hanc₂
  obtain ⟨l, hl, hνl⟩ := cellLCA_of_common_ancestor hνx₁ hνx₂
  have hl_mem : l ∈ T.skeleton := T.skeleton_lca_closed x₁ hx₁ x₂ hx₂ l hl
  have hl_eq : l = ν := by
    have hle := (DiscPoint.isAncestorOrEq_iff.mp hνl).1
    rcases eq_or_lt_of_le hle with hlev | hlt
    · have h0 : (ν.level - l.level).toNat = 0 := by omega
      have := (DiscPoint.isAncestorOrEq_iff.mp hνl).2
      rw [h0, DiscPoint.ancestor_zero] at this
      exact this
    · exfalso
      have hspec := cellLCA_spec hl
      have hc₁_lev : c₁.level = ν.level - 1 := by rw [← hp₁]; simp
      have hc₂_lev : c₂.level = ν.level - 1 := by rw [← hp₂]; simp
      have h1 := (DiscPoint.isAncestorOrEq_iff.mp
        (ancestor_of_common_desc hspec.1 hanc₁ (by omega))).2
      have h2' := (DiscPoint.isAncestorOrEq_iff.mp
        (ancestor_of_common_desc hspec.2.1 hanc₂ (by omega))).2
      rw [hc₁_lev] at h1
      rw [hc₂_lev] at h2'
      exact hne (h1.symm.trans h2')
  rwa [← hl_eq]

theorem isOrdinary_mem_skeleton {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (h : T.IsOrdinary ν) : ν ∈ T.skeleton :=
  T.mem_skeleton_of_two_le_nonEmptyChildCount h.2

theorem children_subset_nodes_of_isOrdinary {D : ℕ} (T : CompressedQuadtree D)
    {ν ch : DiscPoint D} (hord : T.IsOrdinary ν) (hch : ch ∈ ν.childrenFinset) :
    ch ∈ T.nodes := by
  rw [T.nodes_eq, Finset.mem_union]
  right
  rw [Finset.mem_biUnion]
  exact ⟨ν, Finset.mem_filter.mpr ⟨T.isOrdinary_mem_skeleton hord, hord.2⟩, hch⟩

/-- `0 < T.nonEmptyChildCount ν` iff `ν` has a strict descendant in `T.skeleton`. -/
theorem nonEmptyChildCount_pos_iff {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    0 < T.nonEmptyChildCount ν ↔ ∃ x ∈ T.skeleton, DiscPoint.IsAncestor ν x := by
  constructor
  · intro hpos
    obtain ⟨ch, hch⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff] at hch
    obtain ⟨hpar, x, hx, hchx⟩ := hch
    refine ⟨x, hx, ?_⟩
    obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hchx
    have hch_lev : ch.level = ν.level - 1 := by rw [← hpar]; simp
    exact DiscPoint.isAncestor_iff_level_lt.mpr ⟨by omega, by
      have : (ν.level - x.level).toNat = (ch.level - x.level).toNat + 1 := by omega
      rw [this, DiscPoint.ancestor_succ, heq, hpar]⟩
  · rintro ⟨x, hx, hanc⟩
    have hlt := (DiscPoint.isAncestor_iff_level_lt.mp hanc).1
    set ch := x.ancestor (ν.level - 1 - x.level).toNat
    have hch_par : ch.parent = ν := by
      have : (ν.level - x.level).toNat = (ν.level - 1 - x.level).toNat + 1 := by omega
      rw [← DiscPoint.ancestor_succ, ← this]
      exact (DiscPoint.isAncestor_iff_level_lt.mp hanc).2
    have hch_mem : ch ∈ ν.childrenFinset.filter
        (fun c => ∃ y ∈ T.skeleton, DiscPoint.IsAncestorOrEq c y) := by
      rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
      exact ⟨hch_par, x, hx, DiscPoint.isAncestorOrEq_of_ancestor x _⟩
    exact Finset.card_pos.mpr ⟨ch, hch_mem⟩

theorem isLeaf_iff_no_descendant_nodes {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (hν : ν ∈ T.nodes) :
    T.IsLeaf ν ↔ ¬ ∃ x ∈ T.nodes, DiscPoint.IsAncestor ν x := by
  constructor
  · intro hleaf ⟨x, hx, hanc⟩
    have hno_sk : ¬ ∃ y ∈ T.skeleton, DiscPoint.IsAncestor ν y := by
      rw [← T.nonEmptyChildCount_pos_iff]; have := hleaf.2; omega
    rw [T.nodes_eq, Finset.mem_union] at hx
    rcases hx with hsk | hch
    · exact hno_sk ⟨x, hsk, hanc⟩
    · rw [Finset.mem_biUnion] at hch
      obtain ⟨μ, hμ, hmem⟩ := hch
      rw [Finset.mem_filter] at hμ
      have hpar : x.parent = μ :=
        DiscPoint.isChild_iff.mp (DiscPoint.mem_childrenFinset_iff.mp hmem)
      have hνμ : DiscPoint.IsAncestorOrEq ν μ := by
        have hlt := (DiscPoint.isAncestor_iff_level_lt.mp hanc).1
        have hμ_lev : μ.level = x.level + 1 := by rw [← hpar]; simp
        exact ancestor_of_common_desc (hpar ▸ DiscPoint.isAncestorOrEq_of_parent x)
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc)) (by omega)
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνμ with rfl | hstrict
      · have h1 := hμ.2; have h2 := hleaf.2; unfold nonEmptyChildCount at h2; omega
      · exact hno_sk ⟨μ, hμ.1, hstrict⟩
  · intro hno
    refine ⟨hν, ?_⟩
    by_contra hne0
    obtain ⟨x, hx, hanc⟩ := (T.nonEmptyChildCount_pos_iff ν).mp (Nat.pos_of_ne_zero hne0)
    exact hno ⟨x, T.skeleton_subset_nodes hx, hanc⟩

/-- Every node `ν ∈ T.nodes` is uniquely ordinary, compressed, or a leaf. -/
theorem node_trichotomy {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D} (hν : ν ∈ T.nodes) :
    (T.IsOrdinary ν ∧ ¬ T.IsCompressed ν ∧ ¬ T.IsLeaf ν) ∨
    (¬ T.IsOrdinary ν ∧ T.IsCompressed ν ∧ ¬ T.IsLeaf ν) ∨
    (¬ T.IsOrdinary ν ∧ ¬ T.IsCompressed ν ∧ T.IsLeaf ν) := by
  by_cases h2 : 2 ≤ T.nonEmptyChildCount ν
  · left; exact ⟨⟨hν, h2⟩, fun h => by have := h.2; omega, fun h => by have := h.2; omega⟩
  · by_cases h1 : T.nonEmptyChildCount ν = 1
    · right; left
      exact ⟨fun h => by have := h.2; omega, ⟨hν, h1⟩, fun h => by have := h.2; omega⟩
    · right; right
      have h0 : T.nonEmptyChildCount ν = 0 := by omega
      exact ⟨fun h => by have := h.2; omega, fun h => by have := h.2; omega, ⟨hν, h0⟩⟩

/-- `T.nodes` is closed under pairwise LCAs. -/
theorem nodes_lca_closed {D : ℕ} (T : CompressedQuadtree D) {a b c : DiscPoint D}
    (ha : a ∈ T.nodes) (hb : b ∈ T.nodes) (hlca : cellLCA a b = some c) : c ∈ T.nodes := by
  by_cases hca : c = a
  · rwa [hca]
  · by_cases hcb : c = b
    · rwa [hcb]
    · have hspec := cellLCA_spec hlca
      have lift_sk : ∀ u ∈ T.nodes, c ≠ u → DiscPoint.IsAncestorOrEq c u →
          ∃ u' ∈ T.skeleton, DiscPoint.IsAncestorOrEq c u' ∧ DiscPoint.IsAncestorOrEq u' u := by
        intro u hu hcu hanc
        rw [T.nodes_eq, Finset.mem_union] at hu
        rcases hu with hsk | hch
        · exact ⟨u, hsk, hanc, DiscPoint.isAncestorOrEq_of_ancestor u 0⟩
        · rw [Finset.mem_biUnion] at hch
          obtain ⟨μ, hμ, hmem⟩ := hch
          rw [Finset.mem_filter] at hμ
          have hpar : u.parent = μ :=
            DiscPoint.isChild_iff.mp (DiscPoint.mem_childrenFinset_iff.mp hmem)
          have hstrict : DiscPoint.IsAncestor c u :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hanc).resolve_left hcu
          have hlt := (DiscPoint.isAncestor_iff_level_lt.mp hstrict).1
          have hμ_lev : μ.level = u.level + 1 := by rw [← hpar]; simp
          refine ⟨μ, hμ.1, ancestor_of_common_desc (hpar ▸ DiscPoint.isAncestorOrEq_of_parent u)
            hanc (by omega), hpar ▸ DiscPoint.isAncestorOrEq_of_parent u⟩
      obtain ⟨a', ha'sk, hca', ha'a⟩ := lift_sk a ha hca hspec.1
      obtain ⟨b', hb'sk, hcb', hb'b⟩ := lift_sk b hb hcb hspec.2.1
      obtain ⟨l, hl, hcl⟩ := cellLCA_of_common_ancestor hca' hcb'
      have hl_sk : l ∈ T.skeleton := T.skeleton_lca_closed a' ha'sk b' hb'sk l hl
      have hspec_l := cellLCA_spec hl
      have hla : DiscPoint.IsAncestorOrEq l a := hspec_l.1.trans ha'a
      have hlb : DiscPoint.IsAncestorOrEq l b := hspec_l.2.1.trans hb'b
      have hlc : DiscPoint.IsAncestorOrEq l c := hspec.2.2 l hla hlb
      have heq : l = c := by
        have l1 := (DiscPoint.isAncestorOrEq_iff.mp hcl).1
        have l2 := (DiscPoint.isAncestorOrEq_iff.mp hlc).1
        have h0 : (c.level - l.level).toNat = 0 := by omega
        have := (DiscPoint.isAncestorOrEq_iff.mp hcl).2
        rw [h0, DiscPoint.ancestor_zero] at this
        exact this
      rw [← heq]
      exact T.skeleton_subset_nodes hl_sk

/-- Node-count bound: `|T.nodes| ≤ (2^(D - 1) + 1) * (2 * |T.points| + 1)`. -/
theorem nodes_card_le {D : ℕ} (T : CompressedQuadtree D) :
    T.nodes.card ≤ (2 ^ (D - 1) + 1) * (2 * T.points.card + 1) := by
  rw [T.nodes_eq]
  let ord := T.skeleton.filter fun ν =>
    2 ≤ (ν.childrenFinset.filter fun ch =>
      ∃ x ∈ T.skeleton, DiscPoint.IsAncestorOrEq ch x).card
  have h1 := Finset.card_union_le T.skeleton (ord.biUnion DiscPoint.childrenFinset)
  have h2 : (ord.biUnion DiscPoint.childrenFinset).card ≤ T.skeleton.card * 2 ^ (D - 1) := by
    calc _ ≤ ∑ ν ∈ ord, ν.childrenFinset.card := Finset.card_biUnion_le
      _ = ∑ _ν ∈ ord, 2 ^ (D - 1) := by
          apply Finset.sum_congr rfl; intro ν _; exact DiscPoint.card_childrenFinset ν
      _ = ord.card * 2 ^ (D - 1) := by simp [Finset.sum_const]
      _ ≤ T.skeleton.card * 2 ^ (D - 1) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hsk := T.skeleton_card_le
  have h3 : T.skeleton.card + T.skeleton.card * 2 ^ (D - 1) =
      (2 ^ (D - 1) + 1) * T.skeleton.card := by ring
  have h4 : (2 ^ (D - 1) + 1) * T.skeleton.card ≤
      (2 ^ (D - 1) + 1) * (2 * T.points.card + 1) := Nat.mul_le_mul_left _ hsk
  change (T.skeleton ∪ ord.biUnion DiscPoint.childrenFinset).card ≤ _
  omega

/-- For a compressed node `ν`, the unique maximum-level strict descendant of `ν` in `T.skeleton`
(its unique child `ν₁` in the compressed quadtree, `main.tex:838-843`). -/
noncomputable def compChild {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) : DiscPoint D :=
  let S := T.skeleton.filter fun x => DiscPoint.IsAncestor ν x
  if h : S.Nonempty then
    Classical.choose (Finset.exists_max_image S DiscPoint.level h)
  else ν

theorem compChild_spec {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (hc : T.IsCompressed ν) :
    T.compChild ν ∈ T.skeleton ∧
    DiscPoint.IsAncestor ν (T.compChild ν) ∧
    ∀ y ∈ T.nodes, DiscPoint.IsAncestor ν y → DiscPoint.IsAncestorOrEq (T.compChild ν) y := by
  set S := T.skeleton.filter fun x => DiscPoint.IsAncestor ν x
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hanc⟩ := (T.nonEmptyChildCount_pos_iff ν).mp (by have := hc.2; omega)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hanc⟩⟩
  have hdef : T.compChild ν = Classical.choose (Finset.exists_max_image S DiscPoint.level hne) := by
    unfold compChild
    simp only [S, hne, ↓reduceDIte]
  have hmax := Classical.choose_spec (Finset.exists_max_image S DiscPoint.level hne)
  rw [← hdef] at hmax
  obtain ⟨hmem_S, hle_max⟩ := hmax
  rw [Finset.mem_filter] at hmem_S
  obtain ⟨hsk_c, hanc_c⟩ := hmem_S
  -- First show `compChild ν` is an ancestor-or-equal of every `x ∈ S`
  have hall_sk : ∀ x ∈ T.skeleton, DiscPoint.IsAncestor ν x →
      DiscPoint.IsAncestorOrEq (T.compChild ν) x := by
    intro x hx hanc_x
    have hνc := DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_c)
    have hνx := DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_x)
    obtain ⟨l, hl, hνl⟩ := cellLCA_of_common_ancestor hνc hνx
    have hl_sk : l ∈ T.skeleton := T.skeleton_lca_closed _ hsk_c x hx l hl
    -- `l` cannot equal `ν`, because `ν` has only ONE non-empty child!
    have hl_ne : l ≠ ν := by
      intro heq; subst l
      have hlt_c := (DiscPoint.isAncestor_iff_level_lt.mp hanc_c).1
      have hlt_x := (DiscPoint.isAncestor_iff_level_lt.mp hanc_x).1
      set ch1 := (T.compChild ν).ancestor (ν.level - 1 - (T.compChild ν).level).toNat
      set ch2 := x.ancestor (ν.level - 1 - x.level).toNat
      have hpar1 : ch1.parent = ν := by
        have : (ν.level - (T.compChild ν).level).toNat =
            (ν.level - 1 - (T.compChild ν).level).toNat + 1 := by omega
        rw [← DiscPoint.ancestor_succ, ← this]
        exact (DiscPoint.isAncestor_iff_level_lt.mp hanc_c).2
      have hpar2 : ch2.parent = ν := by
        have : (ν.level - x.level).toNat = (ν.level - 1 - x.level).toNat + 1 := by omega
        rw [← DiscPoint.ancestor_succ, ← this]
        exact (DiscPoint.isAncestor_iff_level_lt.mp hanc_x).2
      have hm1 : ch1 ∈ ν.childrenFinset.filter
          (fun ch => ∃ z ∈ T.skeleton, DiscPoint.IsAncestorOrEq ch z) := by
        rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
        exact ⟨hpar1, T.compChild ν, hsk_c, DiscPoint.isAncestorOrEq_of_ancestor _ _⟩
      have hm2 : ch2 ∈ ν.childrenFinset.filter
          (fun ch => ∃ z ∈ T.skeleton, DiscPoint.IsAncestorOrEq ch z) := by
        rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
        exact ⟨hpar2, x, hx, DiscPoint.isAncestorOrEq_of_ancestor _ _⟩
      have hch_eq : ch1 = ch2 :=
        Finset.card_le_one.mp (by have := hc.2; unfold nonEmptyChildCount at this; omega)
          ch1 hm1 ch2 hm2
      have hch_anc_c : DiscPoint.IsAncestorOrEq ch1 (T.compChild ν) :=
        DiscPoint.isAncestorOrEq_of_ancestor _ _
      have hch_anc_x : DiscPoint.IsAncestorOrEq ch1 x := by
        rw [hch_eq]; exact DiscPoint.isAncestorOrEq_of_ancestor _ _
      have hν_le := (DiscPoint.isAncestorOrEq_iff.mp
        ((cellLCA_spec hl).2.2 ch1 hch_anc_c hch_anc_x)).1
      have hch_lev : ch1.level = ν.level - 1 := by simp [ch1]; omega
      omega
    have hν_anc_l : DiscPoint.IsAncestor ν l :=
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνl).resolve_left hl_ne.symm
    have hl_in_S : l ∈ S := Finset.mem_filter.mpr ⟨hl_sk, hν_anc_l⟩
    have hl_le := hle_max l hl_in_S
    have hlc := (cellLCA_spec hl).1
    have hcl_lev := (DiscPoint.isAncestorOrEq_iff.mp hlc).1
    have hl_eq_c : l = T.compChild ν := by
      have h0 : (l.level - (T.compChild ν).level).toNat = 0 := by omega
      have := (DiscPoint.isAncestorOrEq_iff.mp hlc).2
      rw [h0, DiscPoint.ancestor_zero] at this
      exact this.symm
    rw [← hl_eq_c]
    exact (cellLCA_spec hl).2.1
  refine ⟨hsk_c, hanc_c, fun y hy hanc_y => ?_⟩
  rw [T.nodes_eq, Finset.mem_union] at hy
  rcases hy with hsk | hch
  · exact hall_sk y hsk hanc_y
  · rw [Finset.mem_biUnion] at hch
    obtain ⟨μ, hμ, hmem⟩ := hch
    rw [Finset.mem_filter] at hμ
    have hpar : y.parent = μ :=
      DiscPoint.isChild_iff.mp (DiscPoint.mem_childrenFinset_iff.mp hmem)
    have hνμ : DiscPoint.IsAncestorOrEq ν μ := by
      have hlt := (DiscPoint.isAncestor_iff_level_lt.mp hanc_y).1
      have hμ_lev : μ.level = y.level + 1 := by rw [← hpar]; simp
      exact ancestor_of_common_desc (hpar ▸ DiscPoint.isAncestorOrEq_of_parent y)
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_y)) (by omega)
    rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνμ with rfl | hstrict
    · exfalso; have h1 := hμ.2; have h2 := hc.2; unfold nonEmptyChildCount at h2; omega
    · exact (hall_sk μ hμ.1 hstrict).trans (hpar ▸ DiscPoint.isAncestorOrEq_of_parent y)

/-- Discrete region `V(ν)` associated to a node `ν ∈ T.nodes` (`main.tex:1130-1140`):
- ordinary node: `{ν}`,
- compressed node with child `ν₁`: `{ c | ν.IsAncestorOrEq c ∧ ¬ ν₁.IsAncestorOrEq c }`,
- leaf node: `{ c | ν.IsAncestorOrEq c }`. -/
noncomputable def discRegion {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    Set (DiscPoint D) :=
  if T.IsOrdinary ν then {ν}
  else if T.IsCompressed ν then
    { c | DiscPoint.IsAncestorOrEq ν c ∧ ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) c }
  else if T.IsLeaf ν then
    { c | DiscPoint.IsAncestorOrEq ν c }
  else ∅

/-- Geometric region in `ℝ^{D-1}` (`main.tex:841-843, 856`):
- leaf node: `𝒞_x(ν)`,
- compressed node with child `ν₁`: `rg(ν) = 𝒞_x(ν) \ 𝒞_x(ν₁)`,
- ordinary node: `∅`. -/
noncomputable def geomRegion {D : ℕ} (T : CompressedQuadtree D) (ν : DiscPoint D) :
    Set (EuclideanSpace ℝ (Fin (D - 1))) :=
  if T.IsCompressed ν then ν.cellProj \ (T.compChild ν).cellProj
  else if T.IsLeaf ν then ν.cellProj
  else ∅

theorem geomRegion_of_isCompressed {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (h : T.IsCompressed ν) :
    T.geomRegion ν = ν.cellProj \ (T.compChild ν).cellProj := by
  simp [geomRegion, h]

theorem geomRegion_of_isLeaf {D : ℕ} (T : CompressedQuadtree D) {ν : DiscPoint D}
    (h : T.IsLeaf ν) :
    T.geomRegion ν = ν.cellProj := by
  have hnc : ¬ T.IsCompressed ν := fun hc => by have := h.2; have := hc.2; omega
  simp [geomRegion, hnc, h]

theorem mem_discRegion_of_isCompressed {D : ℕ} (T : CompressedQuadtree D) {ν c : DiscPoint D}
    (h : T.IsCompressed ν) :
    c ∈ T.discRegion ν ↔
      DiscPoint.IsAncestorOrEq ν c ∧ ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) c := by
  have hno : ¬ T.IsOrdinary ν := fun ho => by have := h.2; have := ho.2; omega
  simp [discRegion, hno, h]

/-- Exact characterization: `c ∈ T.discRegion ν` iff `ν` is the deepest (minimum-level) node of
`T.nodes` that is an ancestor-or-equal of `c`. -/
theorem mem_discRegion_iff_deepest {D : ℕ} (T : CompressedQuadtree D)
    {ν c : DiscPoint D} :
    c ∈ T.discRegion ν ↔
      ν ∈ T.nodes ∧ DiscPoint.IsAncestorOrEq ν c ∧
      ∀ μ ∈ T.nodes, DiscPoint.IsAncestorOrEq μ c → DiscPoint.IsAncestorOrEq μ ν := by
  constructor
  · intro hc
    by_cases hν : ν ∈ T.nodes
    · rcases T.node_trichotomy hν with ⟨ho, hnc, hnl⟩ | ⟨hno, hco, hnl⟩ | ⟨hno, hnc, hl⟩
      · have heq : c = ν := by
          simpa [discRegion, ho] using hc
        subst heq
        exact ⟨hν, DiscPoint.isAncestorOrEq_of_ancestor c 0, fun μ _ hμc => hμc⟩
      · have hmem : DiscPoint.IsAncestorOrEq ν c ∧
            ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) c := by
          simpa [discRegion, hno, hco] using hc
        refine ⟨hν, hmem.1, fun μ hμ hμc => ?_⟩
        -- Both `μ` and `ν` are ancestors of `c`, so one is an ancestor of the other
        rcases le_or_gt ν.level μ.level with hle | hlt
        · exact ancestor_of_common_desc hmem.1 hμc hle
        · exfalso
          have hstrict : DiscPoint.IsAncestor ν μ := isAncestor_of_common_desc hμc hmem.1 hlt
          have hcc := (T.compChild_spec hco).2.2 μ hμ hstrict
          exact hmem.2 (hcc.trans hμc)
      · have hmem : DiscPoint.IsAncestorOrEq ν c := by
          simpa [discRegion, hno, hnc, hl] using hc
        refine ⟨hν, hmem, fun μ hμ hμc => ?_⟩
        rcases le_or_gt ν.level μ.level with hle | hlt
        · exact ancestor_of_common_desc hmem hμc hle
        · exfalso
          have hstrict : DiscPoint.IsAncestor ν μ := isAncestor_of_common_desc hμc hmem hlt
          exact (T.isLeaf_iff_no_descendant_nodes hν).mp hl ⟨μ, hμ, hstrict⟩
    · exfalso
      have h1 : ¬ T.IsOrdinary ν := fun h => hν h.1
      have h2 : ¬ T.IsCompressed ν := fun h => hν h.1
      have h3 : ¬ T.IsLeaf ν := fun h => hν h.1
      simp [discRegion, h1, h2, h3] at hc
  · rintro ⟨hν, hνc, hdeep⟩
    rcases T.node_trichotomy hν with ⟨ho, hnc, hnl⟩ | ⟨hno, hco, hnl⟩ | ⟨hno, hnc, hl⟩
    · simp only [discRegion, ho, ↓reduceIte, Set.mem_singleton_iff]
      obtain ⟨hle, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp hνc
      rcases eq_or_lt_of_le hle with hlev | hlt
      · have h0 : (ν.level - c.level).toNat = 0 := by omega
        rw [h0, DiscPoint.ancestor_zero] at heq
        exact heq
      · exfalso
        set ch := c.ancestor (ν.level - 1 - c.level).toNat
        have hch_par : ch.parent = ν := by
          have : (ν.level - c.level).toNat = (ν.level - 1 - c.level).toNat + 1 := by omega
          rw [← DiscPoint.ancestor_succ, ← this]; exact heq
        have hch_mem : ch ∈ T.nodes :=
          T.children_subset_nodes_of_isOrdinary ho
            (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr hch_par))
        have hch_anc : DiscPoint.IsAncestorOrEq ch ν :=
          hdeep ch hch_mem (DiscPoint.isAncestorOrEq_of_ancestor c _)
        have := (DiscPoint.isAncestorOrEq_iff.mp hch_anc).1
        have hch_lev : ch.level = ν.level - 1 := by simp [ch]; omega
        omega
    · simp only [discRegion, hno, hco, ↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨hνc, fun hcc => ?_⟩
      have hspec := T.compChild_spec hco
      have hcmem : T.compChild ν ∈ T.nodes := T.skeleton_subset_nodes hspec.1
      have hle1 := (DiscPoint.isAncestorOrEq_iff.mp (hdeep _ hcmem hcc)).1
      have hlt2 := (DiscPoint.isAncestor_iff_level_lt.mp hspec.2.1).1
      omega
    · simp only [discRegion, hno, hnc, hl, ↓reduceIte, Set.mem_ofPred_eq]
      exact hνc

/-- **Exact partition theorem**: the discrete regions `V(ν)` for `ν ∈ T.nodes` partition
`subtree(T.root)`. -/
theorem discRegion_partition {D : ℕ} (T : CompressedQuadtree D) {c : DiscPoint D}
    (hc : DiscPoint.IsAncestorOrEq T.root c) :
    ∃! ν : DiscPoint D, ν ∈ T.nodes ∧ c ∈ T.discRegion ν := by
  let A := T.nodes.filter fun μ => DiscPoint.IsAncestorOrEq μ c
  have hne : A.Nonempty := ⟨T.root, Finset.mem_filter.mpr ⟨T.root_mem_nodes, hc⟩⟩
  obtain ⟨ν, hν_mem, hν_min⟩ := Finset.exists_min_image A DiscPoint.level hne
  rw [Finset.mem_filter] at hν_mem
  have hdeep : c ∈ T.discRegion ν := by
    rw [T.mem_discRegion_iff_deepest]
    refine ⟨hν_mem.1, hν_mem.2, fun μ hμ hμc => ?_⟩
    have hμ_in : μ ∈ A := Finset.mem_filter.mpr ⟨hμ, hμc⟩
    exact ancestor_of_common_desc hν_mem.2 hμc (hν_min μ hμ_in)
  refine ⟨ν, ⟨hν_mem.1, hdeep⟩, ?_⟩
  rintro μ ⟨hμ, hμ_reg⟩
  have h1 := (T.mem_discRegion_iff_deepest.mp hdeep).2.2 μ hμ
    (T.mem_discRegion_iff_deepest.mp hμ_reg).2.1
  have h2 := (T.mem_discRegion_iff_deepest.mp hμ_reg).2.2 ν hν_mem.1 hν_mem.2
  have l1 := (DiscPoint.isAncestorOrEq_iff.mp h1).1
  have l2 := (DiscPoint.isAncestorOrEq_iff.mp h2).1
  have h0 : (μ.level - ν.level).toNat = 0 := by omega
  have heq := (DiscPoint.isAncestorOrEq_iff.mp h1).2
  rw [h0, DiscPoint.ancestor_zero] at heq
  exact heq.symm

/-- **Geometric cover (`main.tex:856`)**: the leaf boxes `𝒞_x(ν)` and compressed regions
`rg(ν) = 𝒞_x(ν) \ 𝒞_x(ν₁)` cover the root box `𝒞_x(T.root)`. -/
theorem geomRegion_cover {D : ℕ} (T : CompressedQuadtree D)
    {x : EuclideanSpace ℝ (Fin (D - 1))} (hx : x ∈ T.root.cellProj) :
    ∃ ν ∈ T.nodes, (T.IsLeaf ν ∨ T.IsCompressed ν) ∧ x ∈ T.geomRegion ν := by
  classical
  let A := T.nodes.filter fun μ => x ∈ μ.cellProj
  have hne : A.Nonempty := ⟨T.root, Finset.mem_filter.mpr ⟨T.root_mem_nodes, hx⟩⟩
  obtain ⟨ν, hν_mem, hν_min⟩ := Finset.exists_min_image A DiscPoint.level hne
  rw [Finset.mem_filter] at hν_mem
  rcases T.node_trichotomy hν_mem.1 with ⟨ho, _, _⟩ | ⟨_, hco, _⟩ | ⟨_, hnc, hl⟩
  · -- Ordinary node: `x` lies in one of its `2^{D-1}` children, contradicting minimality!
    exfalso
    have hx_box := DiscPoint.mem_cellProj_iff.mp hν_mem.2
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (ν.level - 1) := by positivity
    have h2eq : (2 : ℝ) ^ ν.level = 2 * (2 : ℝ) ^ (ν.level - 1) := by
      have : ν.level = (ν.level - 1) + 1 := by omega
      conv_lhs => rw [this, zpow_add_one₀ two_ne_zero]
      ring
    let ch : DiscPoint D :=
      { level := ν.level - 1
        coord := fun r =>
          if x r ≤ ((2 * ν.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (ν.level - 1) then
            2 * ν.coord r
          else 2 * ν.coord r + 1 }
    have hch_par : ch.parent = ν := by
      ext r
      · simp only [DiscPoint.parent_coord, ch]
        split_ifs <;> omega
      · simp [ch]
    have hch_mem : ch ∈ T.nodes :=
      T.children_subset_nodes_of_isOrdinary ho
        (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr hch_par))
    have hx_ch : x ∈ ch.cellProj := by
      rw [DiscPoint.mem_cellProj_iff]
      intro r
      have hr := hx_box r
      simp only [ch]
      rw [h2eq] at hr
      split_ifs with hle
      · refine ⟨?_, ?_⟩
        · push_cast; linarith [hr.1]
        · exact hle
      · push Not at hle
        refine ⟨hle.le, ?_⟩
        push_cast at hr ⊢
        linarith [hr.2]
    have hle_min := hν_min ch (Finset.mem_filter.mpr ⟨hch_mem, hx_ch⟩)
    simp [ch] at hle_min
  · -- Compressed node: `x ∉ (T.compChild ν).cellProj` by minimality!
    have hspec := T.compChild_spec hco
    have hnot : x ∉ (T.compChild ν).cellProj := by
      intro hin
      have hle_min := hν_min (T.compChild ν)
        (Finset.mem_filter.mpr ⟨T.skeleton_subset_nodes hspec.1, hin⟩)
      have hlt := (DiscPoint.isAncestor_iff_level_lt.mp hspec.2.1).1
      omega
    refine ⟨ν, hν_mem.1, Or.inr hco, ?_⟩
    simp only [geomRegion, hco, ↓reduceIte, Set.mem_sdiff]
    exact ⟨hν_mem.2, hnot⟩
  · refine ⟨ν, hν_mem.1, Or.inl hl, ?_⟩
    simp only [geomRegion, hnc, hl, ↓reduceIte]
    exact hν_mem.2

/-- No strict descendant of `ν` inside `T.discRegion ν` can belong to `T.points`. -/
theorem eq_of_mem_points_of_mem_discRegion {D : ℕ} (T : CompressedQuadtree D)
    {ν p : DiscPoint D} (hp : p ∈ T.points) (hreg : p ∈ T.discRegion ν) : p = ν := by
  have hdeep := (T.mem_discRegion_iff_deepest.mp hreg)
  have h1 := hdeep.2.1
  have h2 := hdeep.2.2 p (T.points_subset_nodes hp) (DiscPoint.isAncestorOrEq_of_ancestor p 0)
  have l1 := (DiscPoint.isAncestorOrEq_iff.mp h1).1
  have l2 := (DiscPoint.isAncestorOrEq_iff.mp h2).1
  have h0 : (ν.level - p.level).toNat = 0 := by omega
  have heq := (DiscPoint.isAncestorOrEq_iff.mp h1).2
  rw [h0, DiscPoint.ancestor_zero] at heq
  exact heq


theorem sortedNodes_size {D : ℕ} (T : CompressedQuadtree D) :
    T.sortedNodes.size = T.nodes.card :=
  sorted_array_card_eq T.sortedNodes T.nodes T.sortedNodes_strict T.sortedNodes_mem

theorem sortedPoints_size {D : ℕ} (T : CompressedQuadtree D) :
    T.sortedPoints.size = T.points.card :=
  sorted_array_card_eq T.sortedPoints T.points T.sortedPoints_strict T.sortedPoints_mem


/-- **Upper cell query `c⁺` / point location (`main.tex:861-864`)**: given `c ∈ subtree(T.root)`,
finds the unique deepest node `ν ∈ T.nodes` containing `c` (so `c ∈ T.discRegion ν`), in
`≤ 2 * Nat.clog 2 (T.nodes.card + 1) + 1` ticks. -/
def cellQueryUpperM {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  if ¬ DiscPoint.IsAncestorOrEq T.root c then
    TimeM.tick 1
    pure none
  else
    let ou ← predInSortedM T.sortedNodes ⟨c⟩
    match ou with
    | none => pure none
    | some u =>
      TimeM.tick 1
      match cellLCA u c with
      | none => pure none
      | some l => predInSortedM T.sortedNodes ⟨l⟩

theorem cellQueryUpperM_time {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    (T.cellQueryUpperM c).time ≤ 2 * Nat.clog 2 (T.nodes.card + 1) + 1 := by
  unfold cellQueryUpperM
  by_cases h : DiscPoint.IsAncestorOrEq T.root c
  · have hnot : ¬ ¬ DiscPoint.IsAncestorOrEq T.root c := not_not.mpr h
    simp only [hnot, ↓reduceIte, TimeM.time_bind]
    have h1 := predInSortedM_time T.sortedNodes ⟨c⟩
    rw [T.sortedNodes_size] at h1
    cases (predInSortedM T.sortedNodes ⟨c⟩).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some u =>
      simp only [TimeM.time_bind, TimeM.time_tick]
      cases cellLCA u c with
      | none => simp only [TimeM.time_pure]; omega
      | some l =>
        dsimp only
        have h2 := predInSortedM_time T.sortedNodes ⟨l⟩
        rw [T.sortedNodes_size] at h2
        omega
  · simp only [h, not_false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    omega

theorem cellQueryUpperM_correct {D : ℕ} (T : CompressedQuadtree D) {c : DiscPoint D}
    (hc : DiscPoint.IsAncestorOrEq T.root c) :
    ∃ ν : DiscPoint D, (T.cellQueryUpperM c).ret = some ν ∧ ν ∈ T.nodes ∧ c ∈ T.discRegion ν := by
  obtain ⟨ν, ⟨hν_mem, hν_reg⟩, _⟩ := T.discRegion_partition hc
  have hdeep := T.mem_discRegion_iff_deepest.mp hν_reg
  refine ⟨ν, ?_, hν_mem, hν_reg⟩
  unfold cellQueryUpperM
  have hnot : ¬ ¬ DiscPoint.IsAncestorOrEq T.root c := not_not.mpr hc
  simp only [hnot, ↓reduceIte, TimeM.ret_bind]
  have hcor1 := predInSortedM_correct T.sortedNodes T.sortedNodes_strict ⟨c⟩
  cases hres1 : (predInSortedM T.sortedNodes ⟨c⟩).ret with
  | none =>
    rw [hres1] at hcor1
    have hlt := hcor1 ⟨ν⟩ ((T.sortedNodes_mem ⟨ν⟩).mpr hν_mem)
    exact absurd hlt (not_lt_of_ge (zOrder_le_of_isAncestorOrEq hdeep.2.1))
  | some u =>
    rw [hres1] at hcor1
    obtain ⟨hu_arr, hu_le, hu_max⟩ := hcor1
    have hu_mem : u ∈ T.nodes := (T.sortedNodes_mem ⟨u⟩).mp hu_arr
    have hν_le_u : (⟨ν⟩ : ZOrderKey D) ≤ ⟨u⟩ :=
      hu_max ⟨ν⟩ ((T.sortedNodes_mem ⟨ν⟩).mpr hν_mem) (zOrder_le_of_isAncestorOrEq hdeep.2.1)
    have hνu : DiscPoint.IsAncestorOrEq ν u :=
      isAncestorOrEq_of_zOrder_between hdeep.2.1 hν_le_u hu_le
    obtain ⟨l, hl, hνl⟩ := cellLCA_of_common_ancestor hνu hdeep.2.1
    simp only [TimeM.ret_bind, hl]
    have hcor2 := predInSortedM_correct T.sortedNodes T.sortedNodes_strict ⟨l⟩
    cases hres2 : (predInSortedM T.sortedNodes ⟨l⟩).ret with
    | none =>
      rw [hres2] at hcor2
      have hlt := hcor2 ⟨ν⟩ ((T.sortedNodes_mem ⟨ν⟩).mpr hν_mem)
      exact absurd hlt (not_lt_of_ge (zOrder_le_of_isAncestorOrEq hνl))
    | some w =>
      rw [hres2] at hcor2
      obtain ⟨hw_arr, hw_le, hw_max⟩ := hcor2
      have hw_mem : w ∈ T.nodes := (T.sortedNodes_mem ⟨w⟩).mp hw_arr
      have hν_le_w : (⟨ν⟩ : ZOrderKey D) ≤ ⟨w⟩ :=
        hw_max ⟨ν⟩ ((T.sortedNodes_mem ⟨ν⟩).mpr hν_mem) (zOrder_le_of_isAncestorOrEq hνl)
      have hνw : DiscPoint.IsAncestorOrEq ν w :=
        isAncestorOrEq_of_zOrder_between hνl hν_le_w hw_le
      congr 1
      -- Prove `w = ν`!
      by_contra hne
      have hνw_strict : DiscPoint.IsAncestor ν w :=
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνw).resolve_left (fun h => hne h.symm)
      rcases T.node_trichotomy hν_mem with ⟨ho, _, _⟩ | ⟨_, hco, _⟩ | ⟨_, _, hleaf⟩
      · -- Ordinary: `l` cannot equal `ν` (since `ν < w ≤ l`), so `l` lies in some child `ch` of `ν`
        have hl_ne_ν : l ≠ ν := by
          intro heq; subst l
          have hlt := zOrder_lt_of_isAncestor hνw_strict
          exact not_lt_of_ge hw_le hlt
        have hνl_strict : DiscPoint.IsAncestor ν l :=
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνl).resolve_left hl_ne_ν.symm
        have hlt_l := (DiscPoint.isAncestor_iff_level_lt.mp hνl_strict).1
        set ch := l.ancestor (ν.level - 1 - l.level).toNat
        have hch_par : ch.parent = ν := by
          have : (ν.level - l.level).toNat = (ν.level - 1 - l.level).toNat + 1 := by omega
          rw [← DiscPoint.ancestor_succ, ← this]
          exact (DiscPoint.isAncestor_iff_level_lt.mp hνl_strict).2
        have hch_mem : ch ∈ T.nodes :=
          T.children_subset_nodes_of_isOrdinary ho
            (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr hch_par))
        have hch_c : DiscPoint.IsAncestorOrEq ch c :=
          (DiscPoint.isAncestorOrEq_of_ancestor l _).trans (cellLCA_spec hl).2.1
        have hch_ν := hdeep.2.2 ch hch_mem hch_c
        have h1 := (DiscPoint.isAncestorOrEq_iff.mp hch_ν).1
        have h2 : ch.level = ν.level - 1 := by simp [ch]; omega
        omega
      · -- Compressed: `compChild ν` is an ancestor of both `w` and `u`, while `l` is a strict
        -- ancestor of `compChild ν`, giving `l < compChild ν ≤ w`, contradicting `w ≤ l`!
        have hcc_spec := T.compChild_spec hco
        have hcc_w : DiscPoint.IsAncestorOrEq (T.compChild ν) w :=
          hcc_spec.2.2 w hw_mem hνw_strict
        have hu_ne_ν : u ≠ ν := by
          intro heq; subst u
          have hl_eq : l = ν := by
            have := cellLCA_of_isAncestorOrEq hdeep.2.1
            rw [hl] at this; exact Option.some.inj this
          subst l
          exact not_lt_of_ge hw_le (zOrder_lt_of_isAncestor hνw_strict)
        have hνu_strict : DiscPoint.IsAncestor ν u :=
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hνu).resolve_left hu_ne_ν.symm
        have hcc_u : DiscPoint.IsAncestorOrEq (T.compChild ν) u :=
          hcc_spec.2.2 u hu_mem hνu_strict
        have hlu : DiscPoint.IsAncestorOrEq l u := (cellLCA_spec hl).1
        have hlc : DiscPoint.IsAncestorOrEq l c := (cellLCA_spec hl).2.1
        have hnot_cc_l : ¬ DiscPoint.IsAncestorOrEq (T.compChild ν) l := by
          intro h1
          have hcc_c : DiscPoint.IsAncestorOrEq (T.compChild ν) c := h1.trans hlc
          have hle1 := (DiscPoint.isAncestorOrEq_iff.mp
            (hdeep.2.2 _ (T.skeleton_subset_nodes hcc_spec.1) hcc_c)).1
          have hlt2 := (DiscPoint.isAncestor_iff_level_lt.mp hcc_spec.2.1).1
          omega
        -- Both `l` and `compChild ν` ancestor `u`, so `l` strictly ancestors `compChild ν`.
        have hl_strict_cc : DiscPoint.IsAncestor l (T.compChild ν) := by
          have hlt : (T.compChild ν).level < l.level := by
            by_contra hle; push Not at hle
            exact hnot_cc_l (ancestor_of_common_desc hlu hcc_u hle)
          exact isAncestor_of_common_desc hcc_u hlu hlt
        have hlt_lw : (⟨l⟩ : ZOrderKey D) < ⟨w⟩ :=
          lt_of_lt_of_le (zOrder_lt_of_isAncestor hl_strict_cc) (zOrder_le_of_isAncestorOrEq hcc_w)
        exact not_lt_of_ge hw_le hlt_lw
      · exact (T.isLeaf_iff_no_descendant_nodes hν_mem).mp hleaf ⟨w, hw_mem, hνw_strict⟩

/-- **Lower cell query `c⁻` (`main.tex:861-863`)**: finds the unique largest (maximum-level)
node `x ∈ T.nodes` contained in `c` (`c.IsAncestorOrEq x`), or `none` if none exists, in
`≤ Nat.clog 2 (T.nodes.card + 1)` ticks. -/
def cellQueryLowerM {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let ox ← succInSortedM T.sortedNodes ⟨c⟩
  match ox with
  | none => pure none
  | some x => if DiscPoint.IsAncestorOrEq c x then pure (some x) else pure none

theorem cellQueryLowerM_time {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    (T.cellQueryLowerM c).time ≤ Nat.clog 2 (T.nodes.card + 1) := by
  unfold cellQueryLowerM
  simp only [TimeM.time_bind]
  have h := succInSortedM_time T.sortedNodes ⟨c⟩
  rw [T.sortedNodes_size] at h
  cases (succInSortedM T.sortedNodes ⟨c⟩).ret with
  | none => simpa using h
  | some x => dsimp only; split_ifs <;> simpa using h

theorem cellQueryLowerM_correct {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    match (T.cellQueryLowerM c).ret with
    | none => ∀ y ∈ T.nodes, ¬ DiscPoint.IsAncestorOrEq c y
    | some x =>
        x ∈ T.nodes ∧ DiscPoint.IsAncestorOrEq c x ∧
        ∀ y ∈ T.nodes, DiscPoint.IsAncestorOrEq c y → DiscPoint.IsAncestorOrEq x y := by
  unfold cellQueryLowerM
  simp only [TimeM.ret_bind]
  have hcor := succInSortedM_correct T.sortedNodes T.sortedNodes_strict ⟨c⟩
  cases hres : (succInSortedM T.sortedNodes ⟨c⟩).ret with
  | none =>
    rw [hres] at hcor
    simp only [TimeM.ret_pure]
    intro y hy hcy
    have hlt := hcor ⟨y⟩ ((T.sortedNodes_mem ⟨y⟩).mpr hy)
    exact not_lt_of_ge (zOrder_le_of_isAncestorOrEq hcy) hlt
  | some x =>
    rw [hres] at hcor
    obtain ⟨hx_arr, hx_ge, hx_min⟩ := hcor
    have hx_mem : x ∈ T.nodes := (T.sortedNodes_mem ⟨x⟩).mp hx_arr
    dsimp only
    split_ifs with hcx
    · simp only [TimeM.ret_pure]
      refine ⟨hx_mem, hcx, fun y hy hcy => ?_⟩
      obtain ⟨l, hl, hcl⟩ := cellLCA_of_common_ancestor hcx hcy
      have hl_mem : l ∈ T.nodes := T.nodes_lca_closed hx_mem hy hl
      have hl_ge : (⟨c⟩ : ZOrderKey D) ≤ ⟨l⟩ := zOrder_le_of_isAncestorOrEq hcl
      have hx_le_l : (⟨x⟩ : ZOrderKey D) ≤ ⟨l⟩ :=
        hx_min ⟨l⟩ ((T.sortedNodes_mem ⟨l⟩).mpr hl_mem) hl_ge
      have hl_le_x : (⟨l⟩ : ZOrderKey D) ≤ ⟨x⟩ := zOrder_le_of_isAncestorOrEq (cellLCA_spec hl).1
      have heq : l = x := congrArg ZOrderKey.pt (le_antisymm hl_le_x hx_le_l)
      rw [← heq]
      exact (cellLCA_spec hl).2.1
    · simp only [TimeM.ret_pure]
      intro y hy hcy
      have hxy := hx_min ⟨y⟩ ((T.sortedNodes_mem ⟨y⟩).mpr hy) (zOrder_le_of_isAncestorOrEq hcy)
      exact hcx (isAncestorOrEq_of_zOrder_between hcy hx_ge hxy)

/-- Subtree non-emptiness query on `T.points` in `≤ Nat.clog 2 (T.points.card + 1)` ticks:
returns `true` iff `∃ p ∈ T.points, c.IsAncestorOrEq p`. -/
def subtreePointsNonemptyM {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    TimeM ℕ Bool := do
  let ox ← succInSortedM T.sortedPoints ⟨c⟩
  match ox with
  | none => pure false
  | some x => pure (decide (DiscPoint.IsAncestorOrEq c x))

theorem subtreePointsNonemptyM_time {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    (T.subtreePointsNonemptyM c).time ≤ Nat.clog 2 (T.points.card + 1) := by
  unfold subtreePointsNonemptyM
  simp only [TimeM.time_bind]
  have h := succInSortedM_time T.sortedPoints ⟨c⟩
  rw [T.sortedPoints_size] at h
  cases (succInSortedM T.sortedPoints ⟨c⟩).ret <;> simpa using h

theorem subtreePointsNonemptyM_correct {D : ℕ} (T : CompressedQuadtree D) (c : DiscPoint D) :
    (T.subtreePointsNonemptyM c).ret = true ↔ ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq c p := by
  unfold subtreePointsNonemptyM
  simp only [TimeM.ret_bind]
  have hcor := succInSortedM_correct T.sortedPoints T.sortedPoints_strict ⟨c⟩
  cases hres : (succInSortedM T.sortedPoints ⟨c⟩).ret with
  | none =>
    rw [hres] at hcor
    simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hp hcp
    exact not_lt_of_ge (zOrder_le_of_isAncestorOrEq hcp)
      (hcor ⟨p⟩ ((T.sortedPoints_mem ⟨p⟩).mpr hp))
  | some x =>
    rw [hres] at hcor
    obtain ⟨hx_arr, hx_ge, hx_min⟩ := hcor
    have hx_mem : x ∈ T.points := (T.sortedPoints_mem ⟨x⟩).mp hx_arr
    simp only [TimeM.ret_pure, decide_eq_true_eq]
    constructor
    · intro hcx; exact ⟨x, hx_mem, hcx⟩
    · rintro ⟨p, hp, hcp⟩
      have hxp := hx_min ⟨p⟩ ((T.sortedPoints_mem ⟨p⟩).mpr hp) (zOrder_le_of_isAncestorOrEq hcp)
      exact isAncestorOrEq_of_zOrder_between hcp hx_ge hxp

end CompressedQuadtree

end Papers.arxiv_2402_14604
