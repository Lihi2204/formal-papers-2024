module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# The Unsubdivided Binary-Tree Counterexample Graph `G_k`

This module constructs and develops the structural theory of the unsubdivided base graph `G_k`
(`SimpleGraph.rawCounterGraph k`, `2 ≤ k`) from Section 2 of Nguyen, Scott, and Seymour
(`arxiv-2401.06685`), formed by attaching a path `M` on `Z` (the `2^(k - 1)` leaves of a depth-`k`
binary tree together with two extra vertices) to the bottom internal tree level:

1. **Vertex sets, `Z`, and adjacency**:
   `SimpleGraph.RawTreeVertex`, `SimpleGraph.RawCounterVertex`, `SimpleGraph.rawCounterZ`, and
   `SimpleGraph.rawCounterGraph` with `_def` and `@[simp, grind =]` endpoint-pair characterizations
   plus decidability.
2. **Distinguished vertices and tree spines**:
   `SimpleGraph.rawRoot`, `SimpleGraph.rawS1`, `SimpleGraph.rawS2`, `SimpleGraph.rawT1`,
   `SimpleGraph.rawT2`, `SimpleGraph.rawA1`, `SimpleGraph.rawA2`, `SimpleGraph.rawQ1`,
   `SimpleGraph.rawQ2`, distinctness and root-neighbor characterizations, the leftmost/rightmost
   root-to-leaf paths `SimpleGraph.rawLeftPath` / `SimpleGraph.rawRightPath`, and the `s₁`–`t₂`
   tree spine `SimpleGraph.rawTreeSpine`.
3. **Horizontal reflection symmetry**:
   the reflection isomorphism `SimpleGraph.rawGraphFlip : rawCounterGraph k ≃g rawCounterGraph k`
   and properties of the distinguished vertices under reflection.
4. **Degree bounds, depth-metric bounds, bypass walks, and `[Nontrivial]` witnesses**:
   `SimpleGraph.rawCounterGraph_neighborSet_encard_le_three`, `SimpleGraph.rawCounterGraph_deg_a1`,
   `SimpleGraph.rawDepth`, `SimpleGraph.rawCounterGraph_edist_root_Z`,
   `SimpleGraph.rawCounterGraph_exists_bypass_walk`, and concrete witnesses at `k = 2` and `k = 3`.

## Main declarations

* `SimpleGraph.RawTreeVertex`, `SimpleGraph.RawCounterVertex`, `SimpleGraph.rawCounterZ`,
  `SimpleGraph.rawCounterZ_def`, `SimpleGraph.mem_rawCounterZ_iff`.
* `SimpleGraph.rawCounterGraph`, `SimpleGraph.rawCounterGraph_adj_def`,
  `SimpleGraph.rawCounterGraph_adj_inl_inl`, `SimpleGraph.rawCounterGraph_adj_inl_inr`,
  `SimpleGraph.rawCounterGraph_adj_inr_inl`, `SimpleGraph.rawCounterGraph_adj_inr_inr`.
* `SimpleGraph.rawRoot`, `SimpleGraph.rawS1`, `SimpleGraph.rawS2`, `SimpleGraph.rawT1`,
  `SimpleGraph.rawT2`, `SimpleGraph.rawA1`, `SimpleGraph.rawA2`, `SimpleGraph.rawQ1`,
  `SimpleGraph.rawQ2`, `SimpleGraph.rawLeftSpineFrom`, `SimpleGraph.rawLeftSpineFrom_zero`,
  `SimpleGraph.rawLeftSpineFrom_succ`, `SimpleGraph.rawLeftPath`, `SimpleGraph.rawLeftPath_def`,
  `SimpleGraph.rawRightPath`, `SimpleGraph.rawRightPath_def`, `SimpleGraph.rawTreeSpine`,
  `SimpleGraph.rawTreeSpine_def`, `SimpleGraph.rawTreeSpine_isPath`.
* `SimpleGraph.rawGraphFlip`, `SimpleGraph.rawGraphFlip_apply`.
* `SimpleGraph.rawCounterGraph_neighborSet_encard_le_three`,
  `SimpleGraph.rawCounterGraph_deg_a1`, `SimpleGraph.rawDepth`, `SimpleGraph.rawDepth_def`,
  `SimpleGraph.rawCounterGraph_depth_le_edist_root`, `SimpleGraph.rawCounterGraph_edist_root_Z`,
  `SimpleGraph.rawCounterGraph_exists_bypass_walk`, `SimpleGraph.rawCounterGraph_witness_two`,
  `SimpleGraph.rawCounterGraph_witness_three`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 298–480):
definition of `G_k` (`rawCounterGraph`), leaf/path subset `Z` (`rawCounterZ`), distinguished
vertices `r, s₁, s₂, t₁, t₂, a₁, a₂, q₁, q₂`, tree spine between `s₁, t₂`,
maximum degree `3`, root-to-`Z` distance `k - 1`, and the `Z`-bypass paths
avoiding any single `v ∈ Z` for `\label{countereasy}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

/-! ### 1. Vertex Types, Leaf Set `Z`, and Graph Adjacency -/

section BaseDefinition

/-- Internal (non-leaf) vertices of the depth-`k` uniform binary tree, indexed by depth
`d < k - 1` and horizontal position `i < 2^d`. -/
abbrev RawTreeVertex (k : ℕ) : Type :=
  Σ d : Fin (k - 1), Fin (2 ^ d.1)

/-- Vertex type of the unsubdivided counterexample graph `G_k`: internal tree vertices together
with `2^(k - 1) + 2` vertices along the bottom path `M`. -/
abbrev RawCounterVertex (k : ℕ) : Type :=
  RawTreeVertex k ⊕ Fin (2 ^ (k - 1) + 2)

/-- The bottom vertex subset `Z` of `G_k`, consisting of the `2^(k - 1)` binary-tree leaves
together with the two non-tree vertices `s₂` and `t₁`. -/
def rawCounterZ (k : ℕ) : Set (RawCounterVertex k) :=
  Set.range Sum.inr

/-- Definitional expansion of `SimpleGraph.rawCounterZ`. -/
lemma rawCounterZ_def (k : ℕ) :
    rawCounterZ k = Set.range (Sum.inr : Fin (2 ^ (k - 1) + 2) → RawCounterVertex k) := rfl

/-- Membership characterization for `SimpleGraph.rawCounterZ`. -/
@[grind =]
lemma mem_rawCounterZ_iff {k : ℕ} {x : RawCounterVertex k} :
    x ∈ rawCounterZ k ↔ ∃ j : Fin (2 ^ (k - 1) + 2), x = Sum.inr j := by
  simp only [rawCounterZ_def, Set.mem_range, eq_comm]

/-- Internal tree vertices `Sum.inl u` never belong to `rawCounterZ k`. -/
@[simp]
lemma inl_notMem_rawCounterZ {k : ℕ} (u : RawTreeVertex k) : Sum.inl u ∉ rawCounterZ k := by
  rw [mem_rawCounterZ_iff]; rintro ⟨_, h⟩; cases h

/-- Bottom-path vertices `Sum.inr j` always belong to `rawCounterZ k`. -/
@[simp]
lemma inr_mem_rawCounterZ {k : ℕ} (j : Fin (2 ^ (k - 1) + 2)) : Sum.inr j ∈ rawCounterZ k := by
  rw [mem_rawCounterZ_iff]; exact ⟨j, rfl⟩

/-- The unsubdivided graph `G_k` of Nguyen, Scott, and Seymour (`2 ≤ k`). For `k < 2`, no internal
tree vertices exist and the graph reduces to the `3`-vertex path on `Fin (2^(k - 1) + 2)`. -/
def rawCounterGraph (k : ℕ) : SimpleGraph (RawCounterVertex k) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v =>
      (v.1.1 = u.1.1 + 1 ∧ (v.2.1 = 2 * u.2.1 ∨ v.2.1 = 2 * u.2.1 + 1)) ∨
        (u.1.1 = v.1.1 + 1 ∧ (u.2.1 = 2 * v.2.1 ∨ u.2.1 = 2 * v.2.1 + 1))
    | Sum.inl u, Sum.inr z => u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3)
    | Sum.inr z, Sum.inl u => u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3)
    | Sum.inr z₁, Sum.inr z₂ => z₁.1 + 1 = z₂.1 ∨ z₂.1 + 1 = z₁.1
  symm := ⟨fun x y h ↦ by
    rcases x with u | z₁ <;> rcases y with v | z₂
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | z
    · rcases h with h | h <;> omega
    · omega⟩

/-- Definitional expansion of adjacency in `SimpleGraph.rawCounterGraph`. -/
lemma rawCounterGraph_adj_def (k : ℕ) (x y : RawCounterVertex k) :
    (rawCounterGraph k).Adj x y =
      match x, y with
      | Sum.inl u, Sum.inl v =>
        (v.1.1 = u.1.1 + 1 ∧ (v.2.1 = 2 * u.2.1 ∨ v.2.1 = 2 * u.2.1 + 1)) ∨
          (u.1.1 = v.1.1 + 1 ∧ (u.2.1 = 2 * v.2.1 ∨ u.2.1 = 2 * v.2.1 + 1))
      | Sum.inl u, Sum.inr z => u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3)
      | Sum.inr z, Sum.inl u => u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3)
      | Sum.inr z₁, Sum.inr z₂ => z₁.1 + 1 = z₂.1 ∨ z₂.1 + 1 = z₁.1 := rfl

/-- Adjacency characterization between two internal tree vertices in `rawCounterGraph k`. -/
@[simp, grind =]
lemma rawCounterGraph_adj_inl_inl {k : ℕ} {u v : RawTreeVertex k} :
    (rawCounterGraph k).Adj (Sum.inl u) (Sum.inl v) ↔
      (v.1.1 = u.1.1 + 1 ∧ (v.2.1 = 2 * u.2.1 ∨ v.2.1 = 2 * u.2.1 + 1)) ∨
        (u.1.1 = v.1.1 + 1 ∧ (u.2.1 = 2 * v.2.1 ∨ u.2.1 = 2 * v.2.1 + 1)) := by
  simp [rawCounterGraph_adj_def]

/-- Adjacency characterization between an internal tree vertex and a `Z`-vertex in
`rawCounterGraph k`. -/
@[simp, grind =]
lemma rawCounterGraph_adj_inl_inr {k : ℕ} {u : RawTreeVertex k} {z : Fin (2 ^ (k - 1) + 2)} :
    (rawCounterGraph k).Adj (Sum.inl u) (Sum.inr z) ↔
      u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3) := by
  simp [rawCounterGraph_adj_def]

/-- Adjacency characterization between a `Z`-vertex and an internal tree vertex in
`rawCounterGraph k`. -/
@[simp, grind =]
lemma rawCounterGraph_adj_inr_inl {k : ℕ} {z : Fin (2 ^ (k - 1) + 2)} {u : RawTreeVertex k} :
    (rawCounterGraph k).Adj (Sum.inr z) (Sum.inl u) ↔
      u.1.1 + 2 = k ∧ (z.1 = 2 * u.2.1 ∨ z.1 = 2 * u.2.1 + 3) := by
  simp [rawCounterGraph_adj_def]

/-- Adjacency characterization between two `Z`-vertices in `rawCounterGraph k`. -/
@[simp, grind =]
lemma rawCounterGraph_adj_inr_inr {k : ℕ} {z₁ z₂ : Fin (2 ^ (k - 1) + 2)} :
    (rawCounterGraph k).Adj (Sum.inr z₁) (Sum.inr z₂) ↔
      z₁.1 + 1 = z₂.1 ∨ z₂.1 + 1 = z₁.1 := by
  simp [rawCounterGraph_adj_def]

/-- Decidable adjacency instance for `SimpleGraph.rawCounterGraph`. -/
instance instDecidableRelRawCounterGraphAdj (k : ℕ) :
    DecidableRel (rawCounterGraph k).Adj := fun x y ↦ by
  rcases x with u | z₁ <;> rcases y with v | z₂
  · rw [rawCounterGraph_adj_inl_inl]
    exact inferInstance
  · rw [rawCounterGraph_adj_inl_inr]
    exact inferInstance
  · rw [rawCounterGraph_adj_inr_inl]
    exact inferInstance
  · rw [rawCounterGraph_adj_inr_inr]
    exact inferInstance

end BaseDefinition

/-! ### 2. Distinguished Vertices and Tree Spines -/

section DistinguishedVertices

/-- Root `r` of the binary tree in `G_k` (`2 ≤ k`). -/
def rawRoot (k : ℕ) (hk : 2 ≤ k) : RawCounterVertex k :=
  Sum.inl ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩

/-- Left endpoint `s₁` of the bottom path `M` in `G_k`. -/
def rawS1 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨0, Nat.add_pos_right _ (by decide)⟩

/-- Neighbor `s₂` of `s₁` along `M` in `G_k` (the left non-tree vertex of `Z`). -/
def rawS2 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨1, by have := Nat.one_le_two_pow (n := k - 1); omega⟩

/-- Neighbor `t₁` of `t₂` along `M` in `G_k` (the right non-tree vertex of `Z`). -/
def rawT1 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨2 ^ (k - 1), by omega⟩

/-- Right endpoint `t₂` of the bottom path `M` in `G_k`. -/
def rawT2 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨2 ^ (k - 1) + 1, by omega⟩

/-- Left child `a₁` of `rawRoot` in `G_k` (`3 ≤ k`). -/
def rawA1 (k : ℕ) (hk : 3 ≤ k) : RawCounterVertex k :=
  Sum.inl ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩

/-- Right child `a₂` of `rawRoot` in `G_k` (`3 ≤ k`). -/
def rawA2 (k : ℕ) (hk : 3 ≤ k) : RawCounterVertex k :=
  Sum.inl ⟨⟨1, by omega⟩, ⟨1, by simp⟩⟩

/-- Leftmost `Z`-vertex `q₁` of the right subtree of `G_k` (`index 2^(k - 2)`). -/
def rawQ1 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨2 ^ (k - 2), by
    have : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega⟩

/-- Rightmost `Z`-vertex `q₂` of the left subtree of `G_k` (`index 2^(k - 2) + 1`). -/
def rawQ2 (k : ℕ) : RawCounterVertex k :=
  Sum.inr ⟨2 ^ (k - 2) + 1, by
    have : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega⟩

lemma rawRoot_def (k : ℕ) (hk : 2 ≤ k) :
    rawRoot k hk = Sum.inl ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩ := rfl

lemma rawS1_def (k : ℕ) : rawS1 k = Sum.inr ⟨0, Nat.add_pos_right _ (by decide)⟩ := rfl

lemma rawS2_def (k : ℕ) :
    rawS2 k = Sum.inr ⟨1, by have := Nat.one_le_two_pow (n := k - 1); omega⟩ := rfl

lemma rawT1_def (k : ℕ) : rawT1 k = Sum.inr ⟨2 ^ (k - 1), by omega⟩ := rfl

lemma rawT2_def (k : ℕ) : rawT2 k = Sum.inr ⟨2 ^ (k - 1) + 1, by omega⟩ := rfl

lemma rawA1_def (k : ℕ) (hk : 3 ≤ k) :
    rawA1 k hk = Sum.inl ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩ := rfl

lemma rawA2_def (k : ℕ) (hk : 3 ≤ k) :
    rawA2 k hk = Sum.inl ⟨⟨1, by omega⟩, ⟨1, by simp⟩⟩ := rfl

lemma rawQ1_def (k : ℕ) :
    rawQ1 k = Sum.inr ⟨2 ^ (k - 2), by
      have : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩ := rfl

lemma rawQ2_def (k : ℕ) :
    rawQ2 k = Sum.inr ⟨2 ^ (k - 2) + 1, by
      have : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩ := rfl

@[simp] lemma rawRoot_notMem_Z {k : ℕ} (hk : 2 ≤ k) : rawRoot k hk ∉ rawCounterZ k := by
  simp [rawRoot_def]

@[simp] lemma rawS1_mem_Z (k : ℕ) : rawS1 k ∈ rawCounterZ k := by simp [rawS1_def]
@[simp] lemma rawS2_mem_Z (k : ℕ) : rawS2 k ∈ rawCounterZ k := by simp [rawS2_def]
@[simp] lemma rawT1_mem_Z (k : ℕ) : rawT1 k ∈ rawCounterZ k := by simp [rawT1_def]
@[simp] lemma rawT2_mem_Z (k : ℕ) : rawT2 k ∈ rawCounterZ k := by simp [rawT2_def]
@[simp] lemma rawA1_notMem_Z {k : ℕ} (hk : 3 ≤ k) : rawA1 k hk ∉ rawCounterZ k := by
  simp [rawA1_def]
@[simp] lemma rawA2_notMem_Z {k : ℕ} (hk : 3 ≤ k) : rawA2 k hk ∉ rawCounterZ k := by
  simp [rawA2_def]
@[simp] lemma rawQ1_mem_Z (k : ℕ) : rawQ1 k ∈ rawCounterZ k := by simp [rawQ1_def]
@[simp] lemma rawQ2_mem_Z (k : ℕ) : rawQ2 k ∈ rawCounterZ k := by simp [rawQ2_def]

/-- Disjointness of `{rawS1 k, rawS2 k}` and `{rawT1 k, rawT2 k}` for `2 ≤ k`. -/
theorem rawS_disjoint_rawT {k : ℕ} (hk : 2 ≤ k) :
    Disjoint ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) {rawT1 k, rawT2 k} := by
  have h2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Set.disjoint_left]
  intro x hxS hxT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, rawS1_def, rawS2_def, rawT1_def,
    rawT2_def] at hxS hxT
  rcases hxS with rfl | rfl <;> rcases hxT with h | h <;>
    exact absurd (Fin.mk.inj (Sum.inr.inj h)) (by omega)

lemma rawS1_ne_rawS2 (k : ℕ) : rawS1 k ≠ rawS2 k := by
  intro h; have := Fin.mk.inj (Sum.inr.inj h); omega

lemma rawT1_ne_rawT2 (k : ℕ) : rawT1 k ≠ rawT2 k := by
  intro h; have := Fin.mk.inj (Sum.inr.inj h); omega

lemma rawQ1_ne_rawQ2 (k : ℕ) : rawQ1 k ≠ rawQ2 k := by
  intro h; have := Fin.mk.inj (Sum.inr.inj h); omega

lemma rawA1_ne_rawA2 {k : ℕ} (hk : 3 ≤ k) : rawA1 k hk ≠ rawA2 k hk := by
  intro h
  have := Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2)
  omega

lemma rawCounterGraph_adj_root_a1 {k : ℕ} (hk : 3 ≤ k) :
    (rawCounterGraph k).Adj (rawRoot k (by omega)) (rawA1 k hk) := by
  rw [rawRoot_def, rawA1_def, rawCounterGraph_adj_inl_inl]
  exact Or.inl ⟨rfl, Or.inl rfl⟩

lemma rawCounterGraph_adj_root_a2 {k : ℕ} (hk : 3 ≤ k) :
    (rawCounterGraph k).Adj (rawRoot k (by omega)) (rawA2 k hk) := by
  rw [rawRoot_def, rawA2_def, rawCounterGraph_adj_inl_inl]
  exact Or.inl ⟨rfl, Or.inr rfl⟩

lemma rawCounterGraph_adj_s1_s2 (k : ℕ) : (rawCounterGraph k).Adj (rawS1 k) (rawS2 k) := by
  rw [rawS1_def, rawS2_def, rawCounterGraph_adj_inr_inr]
  exact Or.inl rfl

lemma rawCounterGraph_adj_t1_t2 (k : ℕ) : (rawCounterGraph k).Adj (rawT1 k) (rawT2 k) := by
  rw [rawT1_def, rawT2_def, rawCounterGraph_adj_inr_inr]
  exact Or.inl rfl

lemma rawCounterGraph_adj_q1_q2 (k : ℕ) : (rawCounterGraph k).Adj (rawQ1 k) (rawQ2 k) := by
  rw [rawQ1_def, rawQ2_def, rawCounterGraph_adj_inr_inr]
  exact Or.inl rfl

/-- Exact neighbor characterization of `rawRoot k hk` for `2 ≤ k`. -/
theorem rawCounterGraph_adj_root_iff {k : ℕ} (hk : 2 ≤ k) {y : RawCounterVertex k} :
    (rawCounterGraph k).Adj (rawRoot k hk) y ↔
      if h3 : 3 ≤ k then y = rawA1 k h3 ∨ y = rawA2 k h3
      else y = rawS1 k ∨ y = rawT2 k := by
  rw [rawRoot_def]
  by_cases h3 : 3 ≤ k
  · rw [dite_eq_left h3]
    rcases y with ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ | ⟨z, hz⟩
    · rw [rawCounterGraph_adj_inl_inl, rawA1_def, rawA2_def]
      constructor
      · rintro (⟨hd1, hj'⟩ | ⟨hd0, _⟩)
        · have hd_eq : d = 1 := hd1
          subst hd_eq
          rcases hj' with hj0 | hj1
          · exact Or.inl (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hj0))))
          · exact Or.inr (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hj1))))
        · dsimp only at hd0; omega
      · rintro (h | h) <;> rcases Sum.inl.inj h with h' <;> cases h'
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rw [rawCounterGraph_adj_inl_inr]
      constructor
      · rintro ⟨hd2, _⟩; dsimp only at hd2; omega
      · rintro (h | h) <;> cases h
  · rw [dite_eq_right h3]
    have hk2 : k = 2 := by omega
    subst hk2
    rcases y with ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ | ⟨z, hz⟩
    · rw [rawCounterGraph_adj_inl_inl]
      constructor
      · rintro (⟨hd1, _⟩ | ⟨hd0, _⟩) <;> dsimp only at * <;> omega
      · rintro (h | h) <;> cases h
    · rw [rawCounterGraph_adj_inl_inr, rawS1_def, rawT2_def]
      constructor
      · rintro ⟨_, hz0 | hz3⟩
        · exact Or.inl (congrArg Sum.inr (Fin.ext hz0))
        · exact Or.inr (congrArg Sum.inr (Fin.ext hz3))
      · rintro (h | h)
        · exact ⟨rfl, Or.inl (Fin.mk.inj (Sum.inr.inj h))⟩
        · exact ⟨rfl, Or.inr (Fin.mk.inj (Sum.inr.inj h))⟩

/-- Exact neighbor characterization of `rawS1 k` for `2 ≤ k`. -/
theorem rawCounterGraph_adj_s1_iff {k : ℕ} (hk : 2 ≤ k) {y : RawCounterVertex k} :
    (rawCounterGraph k).Adj (rawS1 k) y ↔
      y = Sum.inl ⟨⟨k - 2, by omega⟩, ⟨0, Nat.two_pow_pos _⟩⟩ ∨ y = rawS2 k := by
  rw [rawS1_def, rawS2_def]
  rcases y with ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ | ⟨z, hz⟩
  · rw [rawCounterGraph_adj_inr_inl]
    constructor
    · rintro ⟨hdk, hz'⟩
      dsimp only at hdk hz'
      refine Or.inl (congrArg Sum.inl ?_)
      have hd_eq : d = k - 2 := by omega
      have hj_eq : j = 0 := by omega
      subst hd_eq hj_eq
      rfl
    · rintro (h | h)
      · rcases Sum.inl.inj h with h'; cases h'
        exact ⟨by dsimp only; omega, Or.inl rfl⟩
      · cases h
  · rw [rawCounterGraph_adj_inr_inr]
    constructor
    · rintro (h01 | h10)
      · exact Or.inr (congrArg Sum.inr (Fin.ext (by dsimp only at h01 ⊢; omega)))
      · dsimp only at h10; omega
    · rintro (h | h)
      · cases h
      · exact Or.inl (Fin.mk.inj (Sum.inr.inj h)).symm

/-- Canonical leftmost tree path starting from `(d, 0)` down to `Sum.inr ⟨0, _⟩` (`rawS1 k`)
in `n + 1` steps, where `d + n + 2 = k`. -/
def rawLeftSpineFrom {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k),
      (rawCounterGraph k).Walk (Sum.inl ⟨⟨d, by omega⟩, ⟨0, Nat.two_pow_pos _⟩⟩)
        (Sum.inr ⟨0, Nat.add_pos_right _ (by decide)⟩)
  | d, 0, hdn =>
    Walk.cons (rawCounterGraph_adj_inl_inr.mpr ⟨by omega, Or.inl rfl⟩) Walk.nil
  | d, n + 1, hdn =>
    Walk.cons (rawCounterGraph_adj_inl_inl.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      (rawLeftSpineFrom hk (d + 1) n (by omega))

lemma rawLeftSpineFrom_zero {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (hdn : d + 0 + 2 = k) :
    rawLeftSpineFrom hk d 0 hdn =
      Walk.cons (rawCounterGraph_adj_inl_inr.mpr ⟨by omega, Or.inl rfl⟩) Walk.nil := rfl

lemma rawLeftSpineFrom_succ {k : ℕ} (hk : 2 ≤ k) (d n : ℕ) (hdn : d + (n + 1) + 2 = k) :
    rawLeftSpineFrom hk d (n + 1) hdn =
      Walk.cons (rawCounterGraph_adj_inl_inl.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
        (rawLeftSpineFrom hk (d + 1) n (by omega)) := rfl

private lemma rawLeftSpineFrom_notMem_Z {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k) {z : RawCounterVertex k},
      z ∈ (rawLeftSpineFrom hk d n hdn).support → z ∈ rawCounterZ k → z = rawS1 k
  | d, 0, hdn, z, hz_sup, hz_Z => by
    dsimp only [rawLeftSpineFrom] at hz_sup
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz_sup
    rcases hz_sup with rfl | rfl
    · simp at hz_Z
    · exact (rawS1_def k).symm
  | d, n + 1, hdn, z, hz_sup, hz_Z => by
    dsimp only [rawLeftSpineFrom] at hz_sup
    rw [Walk.support_cons, List.mem_cons] at hz_sup
    rcases hz_sup with rfl | hz_tail
    · simp at hz_Z
    · exact rawLeftSpineFrom_notMem_Z hk (d + 1) n (by omega) hz_tail hz_Z

private lemma rawLeftSpineFrom_mem_support_ge {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k) {w : RawCounterVertex k},
      w ∈ (rawLeftSpineFrom hk d n hdn).support →
      w = rawS1 k ∨ ∃ (d' : Fin (k - 1)), d ≤ d'.1 ∧ ∃ j' : Fin (2 ^ d'.1), w = Sum.inl ⟨d', j'⟩
  | d, 0, hdn, w, hw => by
    dsimp only [rawLeftSpineFrom] at hw
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inr ⟨⟨d, by omega⟩, le_rfl, ⟨0, Nat.two_pow_pos _⟩, rfl⟩
    · exact Or.inl (rawS1_def k).symm
  | d, n + 1, hdn, w, hw => by
    dsimp only [rawLeftSpineFrom] at hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Or.inr ⟨⟨d, by omega⟩, le_rfl, ⟨0, Nat.two_pow_pos _⟩, rfl⟩
    · rcases rawLeftSpineFrom_mem_support_ge hk (d + 1) n (by omega) hw' with
        rfl | ⟨d', hd', j', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨d', by omega, j', rfl⟩

private lemma rawLeftSpineFrom_isPath {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k), (rawLeftSpineFrom hk d n hdn).IsPath
  | d, 0, hdn => by
    dsimp only [rawLeftSpineFrom]
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | d, n + 1, hdn => by
    dsimp only [rawLeftSpineFrom]
    refine Walk.IsPath.cons (rawLeftSpineFrom_isPath hk (d + 1) n (by omega)) ?_
    intro hmem
    rcases rawLeftSpineFrom_mem_support_ge hk (d + 1) n (by omega) hmem with h | ⟨d', hd', _, h⟩
    · rw [rawS1_def] at h; cases h
    · have hdeq := Fin.mk.inj (Sigma.ext_iff.mp (Sum.inl.inj h)).1
      omega

private lemma mem_rawLeftSpineFrom_fst_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k) {u : RawTreeVertex k},
      Sum.inl u ∈ (rawLeftSpineFrom hk d n hdn).support → d ≤ u.1.1 ∧ u.2.1 = 0
  | d, 0, hdn, u, hu => by
    dsimp only [rawLeftSpineFrom] at hu
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hu
    rcases hu with h | h
    · cases Sum.inl.inj h
      exact ⟨le_rfl, rfl⟩
    · cases h
  | d, n + 1, hdn, u, hu => by
    dsimp only [rawLeftSpineFrom] at hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with h | hu'
    · cases Sum.inl.inj h
      exact ⟨le_rfl, rfl⟩
    · have ih := mem_rawLeftSpineFrom_fst_eq_zero hk (d + 1) n (by omega) hu'
      exact ⟨by omega, ih.2⟩

private lemma rawLeftSpineFrom_step_mem_support {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d n : ℕ) (hdn : d + n + 2 = k) (hn : 1 ≤ n),
      Sum.inl ⟨⟨d + 1, by omega⟩, ⟨0, Nat.two_pow_pos _⟩⟩ ∈ (rawLeftSpineFrom hk d n hdn).support
  | d, 0, _, hn => by omega
  | d, _ + 1, _, _ => by
    dsimp only [rawLeftSpineFrom]
    rw [Walk.support_cons, List.mem_cons]
    exact Or.inr (Walk.start_mem_support _)

/-- Canonical tree path in `rawCounterGraph k` (`2 ≤ k`) from `rawRoot k hk` down the leftmost
branch to `rawS1 k`. -/
def rawLeftPath (k : ℕ) (hk : 2 ≤ k) : (rawCounterGraph k).Walk (rawRoot k hk) (rawS1 k) :=
  (rawLeftSpineFrom hk 0 (k - 2) (by omega)).copy (rawRoot_def k hk).symm (rawS1_def k).symm

lemma rawLeftPath_def (k : ℕ) (hk : 2 ≤ k) :
    rawLeftPath k hk =
      (rawLeftSpineFrom hk 0 (k - 2) (by omega)).copy (rawRoot_def k hk).symm (rawS1_def k).symm :=
  rfl

lemma rawLeftPath_isPath {k : ℕ} (hk : 2 ≤ k) : (rawLeftPath k hk).IsPath := by
  rw [rawLeftPath, Walk.isPath_copy]
  exact rawLeftSpineFrom_isPath hk 0 (k - 2) (by omega)

lemma rawLeftPath_mem_Z_eq {k : ℕ} (hk : 2 ≤ k) {z : RawCounterVertex k}
    (hz_sup : z ∈ (rawLeftPath k hk).support) (hz_Z : z ∈ rawCounterZ k) : z = rawS1 k := by
  rw [rawLeftPath, Walk.support_copy] at hz_sup
  exact rawLeftSpineFrom_notMem_Z hk 0 (k - 2) (by omega) hz_sup hz_Z

lemma mem_rawLeftPath_support_left_eq {k : ℕ} (hk : 2 ≤ k) {u : RawTreeVertex k}
    (hu : Sum.inl u ∈ (rawLeftPath k hk).support) : u.2.1 = 0 := by
  rw [rawLeftPath, Walk.support_copy] at hu
  exact (mem_rawLeftSpineFrom_fst_eq_zero hk 0 (k - 2) (by omega) hu).2

lemma rawA1_mem_rawLeftPath_support {k : ℕ} (hk : 3 ≤ k) :
    rawA1 k hk ∈ (rawLeftPath k (by omega)).support := by
  rw [rawLeftPath, Walk.support_copy, rawA1_def]
  exact rawLeftSpineFrom_step_mem_support (by omega) 0 (k - 2) (by omega) (by omega)

end DistinguishedVertices

/-! ### 3. Horizontal Reflection Symmetry and Tree Spine -/

section ReflectionSymmetry

/-- Left–right reflection automorphism of `rawCounterGraph k`. -/
def rawGraphFlip (k : ℕ) : rawCounterGraph k ≃g rawCounterGraph k where
  toFun
    | Sum.inl u => Sum.inl ⟨u.1, ⟨2 ^ u.1.1 - 1 - u.2.1, by omega⟩⟩
    | Sum.inr z => Sum.inr ⟨2 ^ (k - 1) + 1 - z.1, by omega⟩
  invFun
    | Sum.inl u => Sum.inl ⟨u.1, ⟨2 ^ u.1.1 - 1 - u.2.1, by omega⟩⟩
    | Sum.inr z => Sum.inr ⟨2 ^ (k - 1) + 1 - z.1, by omega⟩
  left_inv x := by
    rcases x with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ | ⟨z, hz⟩
    · apply congrArg Sum.inl
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only [Fin.val_mk] at hi ⊢
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv x := by
    rcases x with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ | ⟨z, hz⟩
    · apply congrArg Sum.inl
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only [Fin.val_mk] at hi ⊢
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  map_rel_iff' {x y} := by
    have hflip_step : ∀ {d e i j : ℕ}, i < 2 ^ d → j < 2 ^ e → e = d + 1 →
        ((2 ^ e - 1 - j = 2 * (2 ^ d - 1 - i) ∨ 2 ^ e - 1 - j = 2 * (2 ^ d - 1 - i) + 1) ↔
          (j = 2 * i ∨ j = 2 * i + 1)) := fun {d e i j} hi hj he ↦ by
      subst he
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hflip_leaf : ∀ {d i z : ℕ}, i < 2 ^ d → z < 2 ^ (k - 1) + 2 → d + 2 = k →
        ((2 ^ (k - 1) + 1 - z = 2 * (2 ^ d - 1 - i) ∨
            2 ^ (k - 1) + 1 - z = 2 * (2 ^ d - 1 - i) + 3) ↔
          (z = 2 * i ∨ z = 2 * i + 3)) := fun {d i z} hi hz hd2 ↦ by
      have hpow : 2 ^ (k - 1) = 2 * 2 ^ d := by
        have hk1 : k - 1 = d + 1 := by omega
        rw [hk1, Nat.pow_succ, Nat.mul_comm]
      omega
    rcases x with ⟨⟨dx, hx⟩, ⟨ix, hix⟩⟩ | ⟨zx, hzx⟩ <;>
      rcases y with ⟨⟨dy, hy⟩, ⟨iy, hiy⟩⟩ | ⟨zy, hzy⟩
    · simp only [Equiv.coe_fn_mk]
      rw [rawCounterGraph_adj_inl_inl, rawCounterGraph_adj_inl_inl]
      dsimp only
      constructor
      · rintro (⟨hdy, hstep⟩ | ⟨hdx, hstep⟩)
        · exact Or.inl ⟨hdy, (hflip_step hix hiy hdy).mp hstep⟩
        · exact Or.inr ⟨hdx, (hflip_step hiy hix hdx).mp hstep⟩
      · rintro (⟨hdy, hstep⟩ | ⟨hdx, hstep⟩)
        · exact Or.inl ⟨hdy, (hflip_step hix hiy hdy).mpr hstep⟩
        · exact Or.inr ⟨hdx, (hflip_step hiy hix hdx).mpr hstep⟩
    · simp only [Equiv.coe_fn_mk]
      rw [rawCounterGraph_adj_inl_inr, rawCounterGraph_adj_inl_inr]
      exact and_congr_right fun hdx ↦ hflip_leaf hix hzy hdx
    · simp only [Equiv.coe_fn_mk]
      rw [rawCounterGraph_adj_inr_inl, rawCounterGraph_adj_inr_inl]
      exact and_congr_right fun hdy ↦ hflip_leaf hiy hzx hdy
    · simp only [Equiv.coe_fn_mk]
      rw [rawCounterGraph_adj_inr_inr, rawCounterGraph_adj_inr_inr]
      dsimp only
      omega

/-- Definitional expansion of `SimpleGraph.rawGraphFlip` on vertices. -/
lemma rawGraphFlip_apply (k : ℕ) (x : RawCounterVertex k) :
    rawGraphFlip k x = match x with
      | Sum.inl u => Sum.inl ⟨u.1, ⟨2 ^ u.1.1 - 1 - u.2.1, by omega⟩⟩
      | Sum.inr z => Sum.inr ⟨2 ^ (k - 1) + 1 - z.1, by omega⟩ := by
  cases x <;> rfl

@[simp] lemma rawGraphFlip_toHom_apply (k : ℕ) (x : RawCounterVertex k) :
    (rawGraphFlip k).toHom x = rawGraphFlip k x := rfl

@[simp] lemma rawGraphFlip_symm_eq (k : ℕ) : (rawGraphFlip k).symm = rawGraphFlip k := rfl

@[simp] lemma rawGraphFlip_involutive (k : ℕ) (x : RawCounterVertex k) :
    rawGraphFlip k (rawGraphFlip k x) = x :=
  (rawGraphFlip k).left_inv x

@[simp] lemma rawGraphFlip_mem_Z_iff (k : ℕ) (x : RawCounterVertex k) :
    rawGraphFlip k x ∈ rawCounterZ k ↔ x ∈ rawCounterZ k := by
  rcases x with u | z <;> simp [rawGraphFlip_apply]

@[simp] lemma rawGraphFlip_root {k : ℕ} (hk : 2 ≤ k) :
    rawGraphFlip k (rawRoot k hk) = rawRoot k hk := by
  rw [rawRoot_def, rawGraphFlip_apply]
  apply congrArg Sum.inl
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))

@[simp] lemma rawGraphFlip_s1 (k : ℕ) : rawGraphFlip k (rawS1 k) = rawT2 k := by
  rw [rawS1_def, rawGraphFlip_apply, rawT2_def]
  exact congrArg Sum.inr (Fin.ext (by simp))

@[simp] lemma rawGraphFlip_t2 (k : ℕ) : rawGraphFlip k (rawT2 k) = rawS1 k := by
  rw [← rawGraphFlip_s1, rawGraphFlip_involutive]

@[simp] lemma rawGraphFlip_s2 (k : ℕ) : rawGraphFlip k (rawS2 k) = rawT1 k := by
  rw [rawS2_def, rawGraphFlip_apply, rawT1_def]
  apply congrArg Sum.inr
  refine Fin.ext ?_
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  dsimp only; omega

@[simp] lemma rawGraphFlip_t1 (k : ℕ) : rawGraphFlip k (rawT1 k) = rawS2 k := by
  rw [← rawGraphFlip_s2, rawGraphFlip_involutive]

@[simp] lemma rawGraphFlip_a1 {k : ℕ} (hk : 3 ≤ k) :
    rawGraphFlip k (rawA1 k hk) = rawA2 k hk := by
  rw [rawA1_def, rawGraphFlip_apply, rawA2_def]
  apply congrArg Sum.inl
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))

@[simp] lemma rawGraphFlip_a2 {k : ℕ} (hk : 3 ≤ k) :
    rawGraphFlip k (rawA2 k hk) = rawA1 k hk := by
  rw [← rawGraphFlip_a1 hk, rawGraphFlip_involutive]

@[simp] lemma rawGraphFlip_q1 {k : ℕ} (hk : 3 ≤ k) : rawGraphFlip k (rawQ1 k) = rawQ2 k := by
  rw [rawQ1_def, rawGraphFlip_apply, rawQ2_def]
  apply congrArg Sum.inr
  refine Fin.ext ?_
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  dsimp only; omega

@[simp] lemma rawGraphFlip_q2 {k : ℕ} (hk : 3 ≤ k) : rawGraphFlip k (rawQ2 k) = rawQ1 k := by
  rw [← rawGraphFlip_q1 hk, rawGraphFlip_involutive]

/-- Canonical tree path in `rawCounterGraph k` (`2 ≤ k`) from `rawRoot k hk` down the rightmost
branch to `rawT2 k`. -/
def rawRightPath (k : ℕ) (hk : 2 ≤ k) : (rawCounterGraph k).Walk (rawRoot k hk) (rawT2 k) :=
  ((rawLeftPath k hk).map (rawGraphFlip k).toHom).copy (rawGraphFlip_root hk) (rawGraphFlip_s1 k)

lemma rawRightPath_def (k : ℕ) (hk : 2 ≤ k) :
    rawRightPath k hk =
      ((rawLeftPath k hk).map (rawGraphFlip k).toHom).copy
        (rawGraphFlip_root hk) (rawGraphFlip_s1 k) := rfl

/-- The canonical tree spine of `G_k` (`2 ≤ k`) between `s₁` and `t₂`, obtained by concatenating
the reverse of `rawLeftPath` with `rawRightPath`. -/
def rawTreeSpine (k : ℕ) (hk : 2 ≤ k) : (rawCounterGraph k).Walk (rawS1 k) (rawT2 k) :=
  (rawLeftPath k hk).reverse.append (rawRightPath k hk)

lemma rawTreeSpine_def (k : ℕ) (hk : 2 ≤ k) :
    rawTreeSpine k hk = (rawLeftPath k hk).reverse.append (rawRightPath k hk) := rfl

lemma rawRightPath_isPath {k : ℕ} (hk : 2 ≤ k) : (rawRightPath k hk).IsPath := by
  rw [rawRightPath, Walk.isPath_copy]
  exact (rawLeftPath_isPath hk).map (rawGraphFlip k).injective

lemma rawRightPath_mem_Z_eq {k : ℕ} (hk : 2 ≤ k) {z : RawCounterVertex k}
    (hz_sup : z ∈ (rawRightPath k hk).support) (hz_Z : z ∈ rawCounterZ k) : z = rawT2 k := by
  rw [rawRightPath, Walk.support_copy, Walk.support_map, List.mem_map] at hz_sup
  obtain ⟨w, hw, rfl⟩ := hz_sup
  change rawGraphFlip k w ∈ rawCounterZ k at hz_Z
  rw [rawGraphFlip_mem_Z_iff] at hz_Z
  change rawGraphFlip k w = rawT2 k
  rw [rawLeftPath_mem_Z_eq hk hw hz_Z, rawGraphFlip_s1]

/-- Any vertex shared by `rawLeftPath k hk` and `rawRightPath k hk` is `rawRoot k hk`. -/
lemma rawLeftPath_inter_rawRightPath {k : ℕ} (hk : 2 ≤ k) {x : RawCounterVertex k}
    (hxL : x ∈ (rawLeftPath k hk).support) (hxR : x ∈ (rawRightPath k hk).support) :
    x = rawRoot k hk := by
  rw [rawRightPath, Walk.support_copy, Walk.support_map, List.mem_map] at hxR
  obtain ⟨y, hyL, hxy⟩ := hxR
  change rawGraphFlip k y = x at hxy
  rcases x with ⟨⟨du, hdu⟩, ⟨iu, hiu⟩⟩ | z <;> rcases y with ⟨⟨dv, hdv⟩, ⟨iv, hiv⟩⟩ | z'
  · rw [rawGraphFlip_apply, Sum.inl.injEq] at hxy
    have hu0 := mem_rawLeftPath_support_left_eq hk hxL
    have hv0 := mem_rawLeftPath_support_left_eq hk hyL
    dsimp only at hu0 hv0 hiu hiv
    have hdeq : dv = du := congrArg Fin.val (Sigma.ext_iff.mp hxy).1
    subst hdeq
    have hv_pow : 2 ^ dv - 1 - iv = iu :=
      Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp hxy).2)
    have hpow_le : dv = 0 := by
      rw [hu0, hv0] at hv_pow
      by_contra hne
      have h2 : 2 ≤ 2 ^ dv := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ dv := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    subst hpow_le
    rw [rawRoot_def]
    exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hu0)))
  · rw [rawGraphFlip_apply] at hxy; cases hxy
  · rw [rawGraphFlip_apply] at hxy; cases hxy
  · have hz_s1 : Sum.inr z = rawS1 k := rawLeftPath_mem_Z_eq hk hxL (inr_mem_rawCounterZ z)
    have hz'_s1 : Sum.inr z' = rawS1 k := rawLeftPath_mem_Z_eq hk hyL (inr_mem_rawCounterZ z')
    rw [hz'_s1, rawGraphFlip_s1] at hxy
    exact False.elim ((rawS_disjoint_rawT hk).ne_of_mem (Or.inl rfl) (Or.inr rfl)
      (hz_s1.symm.trans hxy.symm))

/-- The canonical tree spine `rawTreeSpine k hk` from `s₁` to `t₂` is a simple path. -/
theorem rawTreeSpine_isPath {k : ℕ} (hk : 2 ≤ k) : (rawTreeSpine k hk).IsPath := by
  rw [rawTreeSpine, Walk.isPath_append]
  refine ⟨(rawLeftPath_isPath hk).reverse, (rawRightPath_isPath hk).tail, ?_⟩
  rw [List.disjoint_left]
  intro x hxL hxR
  rw [Walk.support_reverse, List.mem_reverse] at hxL
  have hxR_sup : x ∈ (rawRightPath k hk).support := List.tail_subset _ hxR
  have hrx : x = rawRoot k hk := rawLeftPath_inter_rawRightPath hk hxL hxR_sup
  subst hrx
  have hnodup := (rawRightPath_isPath hk).support_nodup
  cases hR : rawRightPath k hk with
  | cons h' r =>
    rw [hR, Walk.support_cons, List.tail_cons] at hxR
    rw [hR, Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 hxR

@[simp] lemma rawRoot_mem_rawTreeSpine_support {k : ℕ} (hk : 2 ≤ k) :
    rawRoot k hk ∈ (rawTreeSpine k hk).support := by
  rw [rawTreeSpine, Walk.mem_support_append_iff]
  exact Or.inr (Walk.start_mem_support _)

lemma rawA1_mem_rawTreeSpine_support {k : ℕ} (hk : 3 ≤ k) :
    rawA1 k hk ∈ (rawTreeSpine k (by omega)).support := by
  rw [rawTreeSpine, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
  exact Or.inl (rawA1_mem_rawLeftPath_support hk)

lemma rawA2_mem_rawTreeSpine_support {k : ℕ} (hk : 3 ≤ k) :
    rawA2 k hk ∈ (rawTreeSpine k (by omega)).support := by
  rw [rawTreeSpine, Walk.mem_support_append_iff]
  right
  rw [rawRightPath, Walk.support_copy, Walk.support_map, List.mem_map]
  exact ⟨rawA1 k hk, rawA1_mem_rawLeftPath_support hk, by simp⟩

lemma rawTreeSpine_mem_Z_iff {k : ℕ} (hk : 2 ≤ k) {z : RawCounterVertex k}
    (hz_sup : z ∈ (rawTreeSpine k hk).support) (hz_Z : z ∈ rawCounterZ k) :
    z = rawS1 k ∨ z = rawT2 k := by
  rw [rawTreeSpine, Walk.mem_support_append_iff] at hz_sup
  rcases hz_sup with hL | hR
  · rw [Walk.support_reverse, List.mem_reverse] at hL
    exact Or.inl (rawLeftPath_mem_Z_eq hk hL hz_Z)
  · exact Or.inr (rawRightPath_mem_Z_eq hk hR hz_Z)

end ReflectionSymmetry

/-! ### 4. Degree Bounds, Depth Metric Bounds, and `Z`-Bypass Walks -/

section DegreeAndMetric

private lemma encard_triple_le_three {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).encard ≤ 3 := by
  calc ({a, b, c} : Set α).encard
      ≤ ({b, c} : Set α).encard + 1 := Set.encard_insert_le {b, c} a
    _ ≤ ({c} : Set α).encard + 1 + 1 := add_le_add (Set.encard_insert_le {c} b) le_rfl
    _ = 3 := by rw [Set.encard_singleton]; rfl

/-- Every vertex of `rawCounterGraph k` has degree at most `3`. -/
theorem rawCounterGraph_neighborSet_encard_le_three (k : ℕ) (x : RawCounterVertex k) :
    ((rawCounterGraph k).neighborSet x).encard ≤ 3 := by
  rcases x with ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ | ⟨z, hz⟩
  · dsimp only at hj
    have hk2 : 2 ≤ k := by omega
    let p : RawCounterVertex k :=
      if hd0 : d = 0 then Sum.inl ⟨⟨d, hd⟩, ⟨j, hj⟩⟩
      else Sum.inl ⟨⟨d - 1, by omega⟩, ⟨j / 2, by
        have hp : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have hd' : d - 1 + 1 = d := by omega
          conv_lhs => rw [← hd', Nat.pow_succ, Nat.mul_comm]
        dsimp only; omega⟩⟩
    let c₁ : RawCounterVertex k :=
      if hbot : d + 2 = k then Sum.inr ⟨2 * j, by
        have hk1 : k - 1 = d + 1 := by omega
        have hp : 2 ^ (k - 1) = 2 * 2 ^ d := by rw [hk1, Nat.pow_succ, Nat.mul_comm]
        omega⟩
      else Sum.inl ⟨⟨d + 1, by omega⟩, ⟨2 * j, by
        dsimp only; rw [Nat.pow_succ, Nat.mul_comm]; omega⟩⟩
    let c₂ : RawCounterVertex k :=
      if hbot : d + 2 = k then Sum.inr ⟨2 * j + 3, by
        have hk1 : k - 1 = d + 1 := by omega
        have hp : 2 ^ (k - 1) = 2 * 2 ^ d := by rw [hk1, Nat.pow_succ, Nat.mul_comm]
        omega⟩
      else Sum.inl ⟨⟨d + 1, by omega⟩, ⟨2 * j + 1, by
        dsimp only; rw [Nat.pow_succ, Nat.mul_comm]; omega⟩⟩
    refine (Set.encard_le_encard (t := {p, c₁, c₂}) fun y hy ↦ ?_).trans
      (encard_triple_le_three p c₁ c₂)
    rw [mem_neighborSet] at hy
    rcases y with ⟨⟨dy, hdy⟩, ⟨jy, hjy⟩⟩ | ⟨zy, hzy⟩
    · dsimp only at hjy
      rw [rawCounterGraph_adj_inl_inl] at hy
      dsimp only at hy
      rcases hy with ⟨hdown, hchild⟩ | ⟨hup, hpar⟩
      · have hne : d + 2 ≠ k := by omega
        have hdy_eq : dy = d + 1 := by omega
        subst hdy_eq
        right
        rcases hchild with h0 | h1
        · left
          dsimp only [c₁]; rw [dite_eq_right hne]
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
        · right
          dsimp only [c₂]; rw [dite_eq_right hne]
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      · have hne : d ≠ 0 := by omega
        have hdy_eq : dy = d - 1 := by omega
        subst hdy_eq
        left
        dsimp only [p]; rw [dite_eq_right hne]
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    · rw [rawCounterGraph_adj_inl_inr] at hy
      dsimp only at hy
      rcases hy with ⟨hbot, hleaf⟩
      right
      rcases hleaf with h0 | h3
      · left
        dsimp only [c₁]; rw [dite_eq_left hbot]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · right
        dsimp only [c₂]; rw [dite_eq_left hbot]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  · let x₀ : RawCounterVertex k := Sum.inr ⟨z, hz⟩
    let l : RawCounterVertex k := if hz0 : z = 0 then x₀ else Sum.inr ⟨z - 1, by omega⟩
    let r : RawCounterVertex k :=
      if hzr : z + 1 < 2 ^ (k - 1) + 2 then Sum.inr ⟨z + 1, hzr⟩ else x₀
    let u : RawCounterVertex k :=
      if hk2 : 2 ≤ k then
        if he : z % 2 = 0 then
          if hlt : z < 2 ^ (k - 1) then
            Sum.inl ⟨⟨k - 2, by omega⟩, ⟨z / 2, by
              have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
                have hk1 : k - 1 = (k - 2) + 1 := by omega
                rw [hk1, Nat.pow_succ, Nat.mul_comm]
              dsimp only; omega⟩⟩
          else x₀
        else if h3 : 3 ≤ z then
          Sum.inl ⟨⟨k - 2, by omega⟩, ⟨(z - 3) / 2, by
            have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
              have hk1 : k - 1 = (k - 2) + 1 := by omega
              rw [hk1, Nat.pow_succ, Nat.mul_comm]
            dsimp only; omega⟩⟩
        else x₀
      else x₀
    refine (Set.encard_le_encard (t := {l, r, u}) fun y hy ↦ ?_).trans
      (encard_triple_le_three l r u)
    rw [mem_neighborSet] at hy
    rcases y with ⟨⟨dy, hdy⟩, ⟨jy, hjy⟩⟩ | ⟨zy, hzy⟩
    · dsimp only at hjy
      have hk2 : 2 ≤ k := by omega
      rw [rawCounterGraph_adj_inr_inl] at hy
      dsimp only at hy
      rcases hy with ⟨hdyk, hz_eq⟩
      have hdy_eq : dy = k - 2 := by omega
      subst hdy_eq
      have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hk1, Nat.pow_succ, Nat.mul_comm]
      right; right
      dsimp only [u]; rw [dite_eq_left hk2]
      rcases hz_eq with h0 | h3
      · have he : z % 2 = 0 := by omega
        have hlt : z < 2 ^ (k - 1) := by omega
        rw [dite_eq_left he, dite_eq_left hlt]
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      · have ho : z % 2 ≠ 0 := by omega
        have h3' : 3 ≤ z := by omega
        rw [dite_eq_right ho, dite_eq_left h3']
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    · rw [rawCounterGraph_adj_inr_inr] at hy
      dsimp only at hy
      rcases hy with hinc | hdec
      · right; left
        have hzr : z + 1 < 2 ^ (k - 1) + 2 := by omega
        dsimp only [r]; rw [dite_eq_left hzr]
        exact congrArg Sum.inr (Fin.ext hinc.symm)
      · left
        have hz0 : z ≠ 0 := by omega
        dsimp only [l]; rw [dite_eq_right hz0]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

/-- For `3 ≤ k`, the left child `rawA1 k hk` of the root has degree exactly `3` in
`rawCounterGraph k`. -/
theorem rawCounterGraph_deg_a1 {k : ℕ} (hk : 3 ≤ k) :
    ((rawCounterGraph k).neighborSet (rawA1 k hk)).encard = 3 := by
  refine le_antisymm (rawCounterGraph_neighborSet_encard_le_three k (rawA1 k hk)) ?_
  let r := rawRoot k (by omega)
  let c₁ : RawCounterVertex k :=
    if h4 : 4 ≤ k then Sum.inl ⟨⟨2, by omega⟩, ⟨0, by simp⟩⟩ else rawS1 k
  let c₂ : RawCounterVertex k :=
    if h4 : 4 ≤ k then Sum.inl ⟨⟨2, by omega⟩, ⟨1, by simp⟩⟩ else Sum.inr ⟨3, by
      have h1 : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩
  have hr : r ∈ (rawCounterGraph k).neighborSet (rawA1 k hk) :=
    (rawCounterGraph_adj_root_a1 hk).symm
  have hc₁ : c₁ ∈ (rawCounterGraph k).neighborSet (rawA1 k hk) := by
    rw [mem_neighborSet, rawA1_def]
    by_cases h4 : 4 ≤ k
    · dsimp only [c₁]; rw [dite_eq_left h4, rawCounterGraph_adj_inl_inl]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · dsimp only [c₁]; rw [dite_eq_right h4, rawS1_def, rawCounterGraph_adj_inl_inr]
      exact ⟨by dsimp only; omega, Or.inl rfl⟩
  have hc₂ : c₂ ∈ (rawCounterGraph k).neighborSet (rawA1 k hk) := by
    rw [mem_neighborSet, rawA1_def]
    by_cases h4 : 4 ≤ k
    · dsimp only [c₂]; rw [dite_eq_left h4, rawCounterGraph_adj_inl_inl]
      exact Or.inl ⟨rfl, Or.inr rfl⟩
    · dsimp only [c₂]; rw [dite_eq_right h4, rawCounterGraph_adj_inl_inr]
      exact ⟨by dsimp only; omega, Or.inr rfl⟩
  have hr1 : r ≠ c₁ := by
    by_cases h4 : 4 ≤ k
    · dsimp only [r, c₁]; rw [dite_eq_left h4, rawRoot_def]
      intro h; have := Fin.mk.inj (Sigma.ext_iff.mp (Sum.inl.inj h)).1; omega
    · dsimp only [r, c₁]; rw [dite_eq_right h4, rawRoot_def, rawS1_def]; intro h; cases h
  have hr2 : r ≠ c₂ := by
    by_cases h4 : 4 ≤ k
    · dsimp only [r, c₂]; rw [dite_eq_left h4, rawRoot_def]
      intro h; have := Fin.mk.inj (Sigma.ext_iff.mp (Sum.inl.inj h)).1; omega
    · dsimp only [r, c₂]; rw [dite_eq_right h4, rawRoot_def]; intro h; cases h
  have h12 : c₁ ≠ c₂ := by
    by_cases h4 : 4 ≤ k
    · dsimp only [c₁, c₂]; rw [dite_eq_left h4, dite_eq_left h4]
      intro h; have := Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2); omega
    · dsimp only [c₁, c₂]; rw [dite_eq_right h4, dite_eq_right h4, rawS1_def]
      intro h; have := Fin.mk.inj (Sum.inr.inj h); omega
  have hsub : ({r, c₁, c₂} : Set (RawCounterVertex k)) ⊆
      (rawCounterGraph k).neighborSet (rawA1 k hk) := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({r, c₁, c₂} : Set (RawCounterVertex k)).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair h12]
    · rfl
    · rintro (h | h) <;> [exact hr1 h; exact hr2 h]
  exact hcard ▸ Set.encard_le_encard hsub

/-- Depth of a vertex in `rawCounterGraph k`: `d` for internal tree vertex `(d, j)` and
`k - 1` for every vertex in `rawCounterZ k`. -/
def rawDepth (k : ℕ) : RawCounterVertex k → ℕ
  | Sum.inl u => u.1.1
  | Sum.inr _ => k - 1

lemma rawDepth_def (k : ℕ) (x : RawCounterVertex k) :
    rawDepth k x = match x with | Sum.inl u => u.1.1 | Sum.inr _ => k - 1 := rfl

@[simp] lemma rawDepth_inl {k : ℕ} (u : RawTreeVertex k) : rawDepth k (Sum.inl u) = u.1.1 := rfl
@[simp] lemma rawDepth_inr {k : ℕ} (z : Fin (2 ^ (k - 1) + 2)) :
    rawDepth k (Sum.inr z) = k - 1 := rfl
@[simp] lemma rawDepth_root {k : ℕ} (hk : 2 ≤ k) : rawDepth k (rawRoot k hk) = 0 := rfl

lemma rawCounterGraph_depth_step_le {k : ℕ} {x y : RawCounterVertex k}
    (hadj : (rawCounterGraph k).Adj x y) : rawDepth k y ≤ rawDepth k x + 1 := by
  rcases x with u | z₁ <;> rcases y with v | z₂
  · rw [rawCounterGraph_adj_inl_inl] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [rawDepth] <;> omega
  · rw [rawCounterGraph_adj_inl_inr] at hadj
    simp [rawDepth]; omega
  · rw [rawCounterGraph_adj_inr_inl] at hadj
    have := v.1.isLt
    simp [rawDepth]; omega
  · simp [rawDepth]

lemma rawCounterGraph_depth_le_walk_length {k : ℕ} :
    ∀ {x y : RawCounterVertex k} (w : (rawCounterGraph k).Walk x y),
      rawDepth k y ≤ rawDepth k x + w.length
  | _, _, Walk.nil => le_rfl
  | _, _, Walk.cons h q => by
    have h1 := rawCounterGraph_depth_step_le h
    have h2 := rawCounterGraph_depth_le_walk_length q
    rw [Walk.length_cons]
    omega

/-- Depth lower bound for extended distance from `rawRoot k hk` in `rawCounterGraph k`. -/
theorem rawCounterGraph_depth_le_edist_root {k : ℕ} (hk : 2 ≤ k) (x : RawCounterVertex k) :
    (rawDepth k x : ℕ∞) ≤ (rawCounterGraph k).edist (rawRoot k hk) x := by
  by_cases htop : (rawCounterGraph k).edist (rawRoot k hk) x = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top htop
    have hle := rawCounterGraph_depth_le_walk_length w
    rw [rawDepth_root hk, zero_add] at hle
    exact (Nat.cast_le.mpr hle).trans (le_of_eq hw)

/-- Every vertex in `rawCounterZ k` lies at extended distance at least `k - 1` from `rawRoot k hk`
in `rawCounterGraph k`. -/
theorem rawCounterGraph_edist_root_Z {k : ℕ} (hk : 2 ≤ k) {z : RawCounterVertex k}
    (hz : z ∈ rawCounterZ k) :
    ((k - 1 : ℕ) : ℕ∞) ≤ (rawCounterGraph k).edist (rawRoot k hk) z := by
  rw [mem_rawCounterZ_iff] at hz
  obtain ⟨j, rfl⟩ := hz
  have := rawCounterGraph_depth_le_edist_root hk (Sum.inr j)
  simpa using this

private def rawMChainWalk (k a : ℕ) :
    ∀ (n : ℕ) (han : a + n < 2 ^ (k - 1) + 2),
      (rawCounterGraph k).Walk (Sum.inr ⟨a, by omega⟩) (Sum.inr ⟨a + n, han⟩)
  | 0, _ => Walk.nil
  | n + 1, han =>
    Walk.concat (rawMChainWalk k a n (by omega)) (rawCounterGraph_adj_inr_inr.mpr (Or.inl rfl))

private lemma mem_rawMChainWalk_support_iff (k a : ℕ) :
    ∀ (n : ℕ) (han : a + n < 2 ^ (k - 1) + 2) {w : RawCounterVertex k},
      w ∈ (rawMChainWalk k a n han).support ↔
        ∃ m : Fin (2 ^ (k - 1) + 2), w = Sum.inr m ∧ a ≤ m.1 ∧ m.1 ≤ a + n
  | 0, han, w => by
    simp only [rawMChainWalk, Walk.support_nil, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨⟨a, han⟩, rfl, le_rfl, le_rfl⟩
    · rintro ⟨m, rfl, h1, h2⟩
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  | n + 1, han, w => by
    dsimp only [rawMChainWalk]
    rw [Walk.support_concat, List.mem_append, List.mem_singleton,
      mem_rawMChainWalk_support_iff k a n (by omega)]
    constructor
    · rintro (⟨m, rfl, h1, h2⟩ | rfl)
      · exact ⟨m, rfl, h1, by omega⟩
      · exact ⟨⟨a + (n + 1), han⟩, rfl, by dsimp only; omega, le_rfl⟩
    · rintro ⟨m, rfl, h1, h2⟩
      rcases Nat.lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inl ⟨m, rfl, h1, by omega⟩
      · exact Or.inr (congrArg Sum.inr (Fin.ext heq))

private lemma rawMChainWalk_isPath (k a : ℕ) :
    ∀ (n : ℕ) (han : a + n < 2 ^ (k - 1) + 2), (rawMChainWalk k a n han).IsPath
  | 0, _ => Walk.IsPath.nil
  | n + 1, han => by
    dsimp only [rawMChainWalk]
    refine (rawMChainWalk_isPath k a n (by omega)).concat ?_ _
    rw [mem_rawMChainWalk_support_iff]
    rintro ⟨m, hm, _, h2⟩
    have := Fin.mk.inj (Sum.inr.inj hm)
    omega

/-- For any `2 ≤ k` and any vertex `v ∈ rawCounterZ k`, there exists a simple path in
`rawCounterGraph k` between `{rawS1 k, rawS2 k}` and `{rawT1 k, rawT2 k}` that avoids `v` and
passes only through `rawCounterZ k` and bottom internal tree vertices of `rawDepth = k - 2`. -/
theorem rawCounterGraph_exists_bypass_walk {k : ℕ} (hk : 2 ≤ k) {v : RawCounterVertex k}
    (hv : v ∈ rawCounterZ k) :
    ∃ s ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)),
      ∃ t ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)),
      ∃ p : (rawCounterGraph k).Walk s t, p.IsPath ∧ v ∉ p.support ∧
        ∀ u ∈ p.support, u ∈ rawCounterZ k ∨
          ∃ j : Fin (2 ^ (k - 2)), u = Sum.inl ⟨⟨k - 2, by omega⟩, j⟩ := by
  rw [mem_rawCounterZ_iff] at hv
  obtain ⟨⟨z, hz⟩, rfl⟩ := hv
  have h1_le : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  by_cases hz0 : z = 0
  · subst hz0
    let p₀ := rawMChainWalk k 1 (2 ^ (k - 1) - 1) (by omega)
    let p : (rawCounterGraph k).Walk (rawS2 k) (rawT1 k) :=
      p₀.copy (rawS2_def k).symm (by
        rw [rawT1_def]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
    have hsup : p.support = p₀.support := Walk.support_copy _ _ _
    refine ⟨rawS2 k, Or.inr rfl, rawT1 k, Or.inl rfl, p, ?_, ?_, ?_⟩
    · exact (Walk.isPath_copy _ _ _).mpr (rawMChainWalk_isPath k 1 _ _)
    · rw [hsup, mem_rawMChainWalk_support_iff]
      rintro ⟨m, hm, h1, _⟩
      have := Fin.mk.inj (Sum.inr.inj hm); omega
    · intro u hu
      rw [hsup, mem_rawMChainWalk_support_iff] at hu
      obtain ⟨m, rfl, _⟩ := hu; exact Or.inl (inr_mem_rawCounterZ m)
  · by_cases hz_top : z = 2 ^ (k - 1) + 1
    · subst hz_top
      let p₀ := rawMChainWalk k 0 (2 ^ (k - 1)) (by omega)
      let p : (rawCounterGraph k).Walk (rawS1 k) (rawT1 k) :=
        p₀.copy (rawS1_def k).symm (by
          rw [rawT1_def]
          exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
      have hsup : p.support = p₀.support := Walk.support_copy _ _ _
      refine ⟨rawS1 k, Or.inl rfl, rawT1 k, Or.inl rfl, p, ?_, ?_, ?_⟩
      · exact (Walk.isPath_copy _ _ _).mpr (rawMChainWalk_isPath k 0 _ _)
      · rw [hsup, mem_rawMChainWalk_support_iff]
        rintro ⟨m, hm, _, h2⟩
        have := Fin.mk.inj (Sum.inr.inj hm); omega
      · intro u hu
        rw [hsup, mem_rawMChainWalk_support_iff] at hu
        obtain ⟨m, rfl, _⟩ := hu; exact Or.inl (inr_mem_rawCounterZ m)
    · have hz_range : 1 ≤ z ∧ z ≤ 2 ^ (k - 1) := by omega
      let j : ℕ := (z - 1) / 2
      have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hk1, Nat.pow_succ, Nat.mul_comm]
      have hj_lt : j < 2 ^ (k - 2) := by dsimp only [j]; omega
      have h2j_lt_z : 2 * j < z := by dsimp only [j]; omega
      have hz_lt_2j3 : z < 2 * j + 3 := by dsimp only [j]; omega
      have h2j3_le : 2 * j + 3 ≤ 2 ^ (k - 1) + 1 := by dsimp only [j]; omega
      let u_mid : RawCounterVertex k := Sum.inl ⟨⟨k - 2, by omega⟩, ⟨j, hj_lt⟩⟩
      let v₁ : RawCounterVertex k := Sum.inr ⟨2 * j, by omega⟩
      let v₂ : RawCounterVertex k := Sum.inr ⟨2 * j + 3, by omega⟩
      let p₁₀ := rawMChainWalk k 0 (2 * j) (by omega)
      let p₁ : (rawCounterGraph k).Walk (rawS1 k) v₁ :=
        p₁₀.copy (rawS1_def k).symm (congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
      have hp₁_sup : p₁.support = p₁₀.support := Walk.support_copy _ _ _
      let e₁ : (rawCounterGraph k).Adj v₁ u_mid :=
        rawCounterGraph_adj_inr_inl.mpr ⟨by dsimp only [u_mid]; omega, Or.inl rfl⟩
      let e₂ : (rawCounterGraph k).Adj u_mid v₂ :=
        rawCounterGraph_adj_inl_inr.mpr ⟨by dsimp only [u_mid]; omega, Or.inr rfl⟩
      let p₂₀ := rawMChainWalk k (2 * j + 3) (2 ^ (k - 1) + 1 - (2 * j + 3)) (by omega)
      let p₂ : (rawCounterGraph k).Walk v₂ (rawT2 k) :=
        p₂₀.copy rfl (by rw [rawT2_def]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
      have hp₂_sup : p₂.support = p₂₀.support := Walk.support_copy _ _ _
      let q : (rawCounterGraph k).Walk v₁ (rawT2 k) := Walk.cons e₁ (Walk.cons e₂ p₂)
      let p : (rawCounterGraph k).Walk (rawS1 k) (rawT2 k) := p₁.append q
      have hp₁_mem : ∀ {w : RawCounterVertex k}, w ∈ p₁.support →
          ∃ m : Fin (2 ^ (k - 1) + 2), w = Sum.inr m ∧ m.1 ≤ 2 * j := by
        intro w hw
        rw [hp₁_sup, mem_rawMChainWalk_support_iff] at hw
        obtain ⟨m, rfl, _, h2⟩ := hw
        exact ⟨m, rfl, by omega⟩
      have hp₂_mem : ∀ {w : RawCounterVertex k}, w ∈ p₂.support →
          ∃ m : Fin (2 ^ (k - 1) + 2), w = Sum.inr m ∧ 2 * j + 3 ≤ m.1 := by
        intro w hw
        rw [hp₂_sup, mem_rawMChainWalk_support_iff] at hw
        obtain ⟨m, rfl, h1, _⟩ := hw
        exact ⟨m, rfl, h1⟩
      have hq_path : q.IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons ?_ ?_) ?_
        · exact (Walk.isPath_copy _ _ _).mpr (rawMChainWalk_isPath k (2 * j + 3) _ _)
        · intro hu; obtain ⟨_, h, _⟩ := hp₂_mem hu; dsimp only [u_mid] at h; cases h
        · simp only [Walk.support_cons, List.mem_cons]
          rintro (h | hu)
          · dsimp only [v₁, u_mid] at h; cases h
          · obtain ⟨m, hm, hm_ge⟩ := hp₂_mem hu
            have := Fin.mk.inj (Sum.inr.inj hm); omega
      have hp_path : p.IsPath := by
        rw [Walk.isPath_append]
        refine ⟨(Walk.isPath_copy _ _ _).mpr (rawMChainWalk_isPath k 0 _ _), hq_path.tail, ?_⟩
        rw [List.disjoint_left]
        intro w hw1 hwq
        obtain ⟨m₁, rfl, hm₁⟩ := hp₁_mem hw1
        simp only [q, Walk.support_cons, List.tail_cons, List.mem_cons] at hwq
        rcases hwq with h | hw2
        · dsimp only [u_mid] at h; cases h
        · obtain ⟨m₂, hm₂, hm₂_ge⟩ := hp₂_mem hw2
          have := Fin.mk.inj (Sum.inr.inj hm₂); omega
      refine ⟨rawS1 k, Or.inl rfl, rawT2 k, Or.inr rfl, p, hp_path, ?_, ?_⟩
      · intro hmem
        rw [Walk.mem_support_append_iff] at hmem
        rcases hmem with h1 | hq
        · obtain ⟨m, hm, hm_le⟩ := hp₁_mem h1
          have := Fin.mk.inj (Sum.inr.inj hm); omega
        · simp only [q, Walk.support_cons, List.mem_cons] at hq
          rcases hq with h | h | h2
          · dsimp only [v₁] at h; have := Fin.mk.inj (Sum.inr.inj h); omega
          · dsimp only [u_mid] at h; cases h
          · obtain ⟨m, hm, hm_ge⟩ := hp₂_mem h2
            have := Fin.mk.inj (Sum.inr.inj hm); omega
      · intro w hw
        rw [Walk.mem_support_append_iff] at hw
        rcases hw with h1 | hq
        · obtain ⟨m, rfl, _⟩ := hp₁_mem h1; exact Or.inl (inr_mem_rawCounterZ m)
        · simp only [q, Walk.support_cons, List.mem_cons] at hq
          rcases hq with rfl | rfl | h2
          · exact Or.inl (inr_mem_rawCounterZ _)
          · exact Or.inr ⟨⟨j, hj_lt⟩, rfl⟩
          · obtain ⟨m, rfl, _⟩ := hp₂_mem h2; exact Or.inl (inr_mem_rawCounterZ m)

/-- Every vertex along the bypass walk of `rawCounterGraph_exists_bypass_walk` lies at extended
distance at least `k - 2` from `rawRoot k hk` in `rawCounterGraph k`. -/
lemma rawCounterGraph_edist_root_ge_sub_two {k : ℕ} (hk : 2 ≤ k) {u : RawCounterVertex k}
    (hu : u ∈ rawCounterZ k ∨ ∃ j : Fin (2 ^ (k - 2)), u = Sum.inl ⟨⟨k - 2, by omega⟩, j⟩) :
    ((k - 2 : ℕ) : ℕ∞) ≤ (rawCounterGraph k).edist (rawRoot k hk) u := by
  have hdep := rawCounterGraph_depth_le_edist_root hk u
  rcases hu with huZ | ⟨j, rfl⟩
  · have hk1 : ((k - 1 : ℕ) : ℕ∞) ≤ (rawCounterGraph k).edist (rawRoot k hk) u :=
      rawCounterGraph_edist_root_Z hk huZ
    exact (Nat.cast_le.mpr (by omega)).trans hk1
  · simpa [rawDepth] using hdep

end DegreeAndMetric

/-! ### 5. Non-Vacuity Witnesses (`k = 2` and `k = 3`) -/

section Witnesses

/-- Non-vacuity and sharpness witness at `k = 2`: `rawRoot` is adjacent to `rawS1` and `rawT2`
(and not `rawS2`), `rawRoot` has distance `1` from `rawS1`, and `rawCounterGraph 2` has degree at
most `3`. -/
theorem rawCounterGraph_witness_two :
    (rawCounterGraph 2).Adj (rawRoot 2 (by decide)) (rawS1 2) ∧
      (rawCounterGraph 2).Adj (rawRoot 2 (by decide)) (rawT2 2) ∧
      ¬ (rawCounterGraph 2).Adj (rawRoot 2 (by decide)) (rawS2 2) ∧
      (1 : ℕ∞) ≤ (rawCounterGraph 2).edist (rawRoot 2 (by decide)) (rawS1 2) ∧
      ∀ x : RawCounterVertex 2, ((rawCounterGraph 2).neighborSet x).encard ≤ 3 := by
  refine ⟨?_, ?_, ?_, ?_, rawCounterGraph_neighborSet_encard_le_three 2⟩
  · rw [rawCounterGraph_adj_root_iff]; simp
  · rw [rawCounterGraph_adj_root_iff]; simp
  · rw [rawCounterGraph_adj_root_iff]
    rw [dite_eq_right (by decide), not_or]
    exact ⟨(rawS1_ne_rawS2 2).symm,
      ((rawS_disjoint_rawT (by decide : 2 ≤ 2)).ne_of_mem (Or.inr rfl) (Or.inr rfl))⟩
  · simpa using rawCounterGraph_edist_root_Z (k := 2) (by decide) (rawS1_mem_Z 2)

/-- Non-vacuity witness at `k = 3`: `rawA1` has degree `3`, `rawRoot` lies at distance at least `2`
from `rawS1`, and `rawCounterGraph_exists_bypass_walk` succeeds around `rawQ1 3`. -/
theorem rawCounterGraph_witness_three :
    ((rawCounterGraph 3).neighborSet (rawA1 3 (by decide))).encard = 3 ∧
      (2 : ℕ∞) ≤ (rawCounterGraph 3).edist (rawRoot 3 (by decide)) (rawS1 3) ∧
      ∃ s ∈ ({rawS1 3, rawS2 3} : Set (RawCounterVertex 3)),
        ∃ t ∈ ({rawT1 3, rawT2 3} : Set (RawCounterVertex 3)),
        ∃ p : (rawCounterGraph 3).Walk s t, p.IsPath ∧ rawQ1 3 ∉ p.support := by
  refine ⟨rawCounterGraph_deg_a1 (by decide), ?_, ?_⟩
  · simpa using rawCounterGraph_edist_root_Z (k := 3) (by decide) (rawS1_mem_Z 3)
  · obtain ⟨s, hs, t, ht, p, hp, hnot, _⟩ :=
      rawCounterGraph_exists_bypass_walk (k := 3) (by decide) (rawQ1_mem_Z 3)
    exact ⟨s, hs, t, ht, p, hp, hnot⟩

end Witnesses

end Papers.arxiv_2401_06685
