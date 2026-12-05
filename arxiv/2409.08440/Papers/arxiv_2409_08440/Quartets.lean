module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.TreeOps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quartet Splits, Trichotomy, and Buneman's 4-Point Condition

This module develops the counting and quartet theory of binary phylogenetic trees needed for
**Lemma 2.1**, **Theorem 3.1**, **Theorem 4.3**, and **Lemma 5.2** of Dempsey, van Iersel, Jones,
and Zeh (`arXiv:2409.08440`):

* Exact vertex and edge counts (`BinaryPhyloTree.card_V_eq`, `BinaryPhyloTree.card_edges_eq`)
  and uniqueness up to isomorphism for `|X| = 2` and `|X| = 3`.
* Path-disjointness characterization `hasQuartetSplit_iff_pathsDisjoint`, quartet trichotomy
  `exists_quartetSplit`, split exclusivity `not_hasQuartetSplit_swap`, and Buneman's 4-point
  condition `hasQuartetSplit_iff_dist_lt`.
* Exact formula `quartetEdges_eq_of_hasQuartetSplit` for `ℒ(Q) = E(T[{a, b}]) ∪ E(T[{c, d}])`,
  quartet restriction isomorphism `restrictIso_quartet_iff`, and restriction invariance
  `restrictPhylo_hasQuartetSplit_iff`.
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

/-! ### 1. Vertex and Edge Counts of Binary Phylogenetic Trees -/

section TreeCounting

variable {X : Type u}

/-- Every binary phylogenetic tree on `n` taxa (`n = Nat.card X`) has `2 * n - 2` vertices. -/
theorem BinaryPhyloTree.card_V_eq (T : BinaryPhyloTree X) :
    Nat.card T.V = 2 * Nat.card X - 2 := by
  classical
  have := T.finite_V
  have := T.finite_X
  let _ : Fintype T.V := Fintype.ofFinite T.V
  let _ : Fintype X := Fintype.ofFinite X
  have h2 : 2 ≤ Fintype.card X := by
    have := T.two_le_ncard_univ
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  have hcard_leaves : T.graph.leaves.card = Fintype.card X := by
    have himg : T.graph.leaves = Finset.univ.image T.leaf := by
      ext v
      simp only [mem_leaves_iff_ncard_eq_one, Finset.mem_image, Finset.mem_univ, true_and,
        ← T.mem_range_leaf_iff, Set.mem_range]
    rw [himg, Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ]
  have hsum_deg : ∑ v : T.V, T.graph.degree v = 2 * T.graph.edgeFinset.card :=
    T.graph.sum_degrees_eq_twice_card_edges
  have hedges : T.graph.edgeFinset.card + 1 = Fintype.card T.V :=
    T.isTree.card_edgeFinset
  have hsplit : ∑ v : T.V, T.graph.degree v =
      ∑ v ∈ T.graph.leaves, T.graph.degree v +
        ∑ v ∈ T.graph.internalNodes, T.graph.degree v := by
    rw [← Finset.sum_union (by
      rw [internalNodes_eq_sdiff]
      exact Finset.disjoint_sdiff)]
    congr 1
    rw [internalNodes_eq_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsum_l : ∑ v ∈ T.graph.leaves, T.graph.degree v = T.graph.leaves.card := by
    calc ∑ v ∈ T.graph.leaves, T.graph.degree v
        = ∑ _v ∈ T.graph.leaves, 1 := Finset.sum_congr rfl fun v hv ↦ mem_leaves_iff.mp hv
      _ = T.graph.leaves.card := by simp
  have hsum_i :
      ∑ v ∈ T.graph.internalNodes, T.graph.degree v = 3 * T.graph.internalNodes.card := by
    calc ∑ v ∈ T.graph.internalNodes, T.graph.degree v
        = ∑ _v ∈ T.graph.internalNodes, 3 := Finset.sum_congr rfl fun v hv ↦ by
            have h3 := (T.isTernary.mem_internalNodes_iff_ncard_eq_three).mp hv
            rw [← T.graph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, h3]
      _ = 3 * T.graph.internalNodes.card := by simp [mul_comm]
  have htot : T.graph.leaves.card + T.graph.internalNodes.card = Fintype.card T.V :=
    T.graph.card_leaves_add_card_internalNodes
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Every binary phylogenetic tree on `n` taxa (`n = Nat.card X`) has `2 * n - 3` edges. -/
theorem BinaryPhyloTree.card_edges_eq (T : BinaryPhyloTree X) :
    T.edges.card = 2 * Nat.card X - 3 := by
  classical
  have := T.finite_V
  let _ : Fintype T.V := Fintype.ofFinite T.V
  have hV := T.card_V_eq
  rw [Nat.card_eq_fintype_card] at hV
  have h2 : 2 ≤ Nat.card X := by
    have := T.two_le_ncard_univ
    rwa [Set.ncard_univ] at this
  have heq : T.edges = T.graph.edgeFinset := by
    ext e
    simp
  have hedges : T.graph.edgeFinset.card + 1 = Fintype.card T.V := T.isTree.card_edgeFinset
  rw [heq]
  omega

/-- Any two binary phylogenetic trees on a `2`-taxon set are isomorphic. -/
theorem BinaryPhyloTree.isIso_of_card_eq_two (T₁ T₂ : BinaryPhyloTree X) (h2 : Nat.card X = 2) :
    T₁.IsIso T₂ := by
  classical
  have := T₁.finite_V
  have := T₂.finite_V
  have := T₁.finite_X
  let _ : Fintype T₁.V := Fintype.ofFinite T₁.V
  let _ : Fintype T₂.V := Fintype.ofFinite T₂.V
  let _ : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 2 := by rwa [Nat.card_eq_fintype_card] at h2
  obtain ⟨a, b, hab, huniv⟩ :=
    Finset.card_eq_two.mp (by rw [Finset.card_univ]; exact hX : (Finset.univ : Finset X).card = 2)
  have hmem2 : ∀ x : X, x = a ∨ x = b := fun x ↦ by
    have := Finset.mem_univ x; rw [huniv] at this; simpa using this
  have hadj_of_two (T : BinaryPhyloTree X) :
      Function.Bijective T.leaf ∧ ∀ x y : X, T.graph.Adj (T.leaf x) (T.leaf y) ↔ x ≠ y := by
    have := T.finite_V
    let _ : Fintype T.V := Fintype.ofFinite T.V
    have hV : Fintype.card T.V = 2 := by
      have := T.card_V_eq; rw [Nat.card_eq_fintype_card] at this; omega
    have hbij : Function.Bijective T.leaf :=
      (Fintype.bijective_iff_injective_and_card T.leaf).mpr ⟨T.leaf.injective, by omega⟩
    refine ⟨hbij, fun x y ↦ ⟨fun h hxy ↦ h.ne (congrArg T.leaf hxy), fun hxy ↦ ?_⟩⟩
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [T.ncard_neighborSet_leaf x]; omega)
    obtain ⟨z, rfl⟩ := hbij.2 w
    have hxz : x ≠ z := fun h ↦ hw.ne (congrArg T.leaf h)
    have hzy : z = y := by
      rcases hmem2 x with rfl | rfl <;> rcases hmem2 y with rfl | rfl <;>
        rcases hmem2 z with rfl | rfl <;>
        first | rfl | exact (hxy rfl).elim | exact (hxz rfl).elim
    rwa [← hzy]
  obtain ⟨hbij1, hadj1⟩ := hadj_of_two T₁
  obtain ⟨hbij2, hadj2⟩ := hadj_of_two T₂
  let e1 : X ≃ T₁.V := Equiv.ofBijective T₁.leaf hbij1
  let e2 : X ≃ T₂.V := Equiv.ofBijective T₂.leaf hbij2
  rw [BinaryPhyloTree.isIso_iff]
  refine ⟨⟨e1.symm.trans e2, ?_⟩, fun x ↦ ?_⟩
  · intro u v
    obtain ⟨x, rfl⟩ := e1.surjective u
    obtain ⟨y, rfl⟩ := e1.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hadj2 x y).trans (hadj1 x y).symm
  · change e2 (e1.symm (e1 x)) = e2 x
    rw [Equiv.symm_apply_apply]

/-- Any two binary phylogenetic trees on a `3`-taxon set are isomorphic. -/
theorem BinaryPhyloTree.isIso_of_card_eq_three (T₁ T₂ : BinaryPhyloTree X) (h3 : Nat.card X = 3) :
    T₁.IsIso T₂ := by
  classical
  have := T₁.finite_V
  have := T₂.finite_V
  have := T₁.finite_X
  let _ : Fintype T₁.V := Fintype.ofFinite T₁.V
  let _ : Fintype T₂.V := Fintype.ofFinite T₂.V
  let _ : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 3 := by rwa [Nat.card_eq_fintype_card] at h3
  have internal_unique (T : BinaryPhyloTree X) :
      ∃ c : T.V, c ∉ Set.range T.leaf ∧
        (∀ v : T.V, v ∉ Set.range T.leaf → v = c) ∧
        (∀ x : X, T.graph.Adj (T.leaf x) c) ∧
        (∀ x y : X, ¬ T.graph.Adj (T.leaf x) (T.leaf y)) := by
    have := T.finite_V
    let _ : Fintype T.V := Fintype.ofFinite T.V
    have hV : Fintype.card T.V = 4 := by
      have := T.card_V_eq; rw [Nat.card_eq_fintype_card] at this; omega
    have hL : T.graph.leaves.card = 3 := by
      have himg : T.graph.leaves = Finset.univ.image T.leaf := by
        ext v
        simp only [mem_leaves_iff_ncard_eq_one, Finset.mem_image, Finset.mem_univ, true_and,
          ← T.mem_range_leaf_iff, Set.mem_range]
      rw [himg, Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ, hX]
    have hI : T.graph.internalNodes.card = 1 := by
      have := T.graph.card_leaves_add_card_internalNodes; omega
    obtain ⟨c, hcset⟩ := Finset.card_eq_one.mp hI
    have hcI : c ∈ T.graph.internalNodes := by rw [hcset]; exact Finset.mem_singleton_self c
    have hcnot : c ∉ Set.range T.leaf := by
      rw [T.notMem_range_leaf_iff]
      exact (T.isTernary.mem_internalNodes_iff_ncard_eq_three).mp hcI
    have huniq : ∀ v : T.V, v ∉ Set.range T.leaf → v = c := by
      intro v hv
      have hvI : v ∈ T.graph.internalNodes :=
        (T.isTernary.mem_internalNodes_iff_ncard_eq_three).mpr (T.notMem_range_leaf_iff.mp hv)
      rw [hcset, Finset.mem_singleton] at hvI
      exact hvI
    have hc3 : (T.graph.neighborSet c).ncard = 3 := T.notMem_range_leaf_iff.mp hcnot
    have hnc : T.graph.neighborSet c = Set.range T.leaf := by
      apply Set.eq_of_subset_of_ncard_le
      · intro v hv
        by_contra hvnot
        exact hv.ne (huniq v hvnot).symm
      · rw [hc3, ← Set.image_univ, Set.ncard_image_of_injective _ T.leaf.injective,
          Set.ncard_univ, Nat.card_eq_fintype_card, hX]
      · exact Set.toFinite _
    have hadj : ∀ x : X, T.graph.Adj (T.leaf x) c := by
      intro x
      have hmem : T.leaf x ∈ T.graph.neighborSet c := by rw [hnc]; exact ⟨x, rfl⟩
      exact hmem.symm
    have hno : ∀ x y : X, ¬ T.graph.Adj (T.leaf x) (T.leaf y) := by
      intro x y hxy
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf x)
      have h1 : c ∈ T.graph.neighborSet (T.leaf x) := hadj x
      have h2 : T.leaf y ∈ T.graph.neighborSet (T.leaf x) := hxy
      rw [hw, Set.mem_singleton_iff] at h1 h2
      exact hcnot ⟨y, h2.trans h1.symm⟩
    exact ⟨c, hcnot, huniq, hadj, hno⟩
  obtain ⟨c₁, hc₁, hu₁, ha₁, hno₁⟩ := internal_unique T₁
  obtain ⟨c₂, hc₂, hu₂, ha₂, hno₂⟩ := internal_unique T₂
  let f : T₁.V → T₂.V := fun v ↦
    if h : ∃ x : X, T₁.leaf x = v then T₂.leaf (Classical.choose h) else c₂
  let g : T₂.V → T₁.V := fun v ↦
    if h : ∃ x : X, T₂.leaf x = v then T₁.leaf (Classical.choose h) else c₁
  have hf_leaf : ∀ x : X, f (T₁.leaf x) = T₂.leaf x := by
    intro x
    have hex : ∃ y : X, T₁.leaf y = T₁.leaf x := ⟨x, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    congr 1
    exact T₁.leaf.injective (Classical.choose_spec hex)
  have hf_c : f c₁ = c₂ := by
    have hno : ¬ ∃ x : X, T₁.leaf x = c₁ := hc₁
    simp only [f, hno, ↓reduceDIte]
  have hg_leaf : ∀ x : X, g (T₂.leaf x) = T₁.leaf x := by
    intro x
    have hex : ∃ y : X, T₂.leaf y = T₂.leaf x := ⟨x, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    congr 1
    exact T₂.leaf.injective (Classical.choose_spec hex)
  have hg_c : g c₂ = c₁ := by
    have hno : ¬ ∃ x : X, T₂.leaf x = c₂ := hc₂
    simp only [g, hno, ↓reduceDIte]
  rw [BinaryPhyloTree.isIso_iff]
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩, hf_leaf⟩
  · intro v
    by_cases hv : v ∈ Set.range T₁.leaf
    · obtain ⟨x, rfl⟩ := hv; rw [hf_leaf, hg_leaf]
    · rw [hu₁ v hv, hf_c, hg_c]
  · intro v
    by_cases hv : v ∈ Set.range T₂.leaf
    · obtain ⟨x, rfl⟩ := hv; rw [hg_leaf, hf_leaf]
    · rw [hu₂ v hv, hg_c, hf_c]
  · intro u v
    by_cases hu : u ∈ Set.range T₁.leaf <;> by_cases hv : v ∈ Set.range T₁.leaf
    · obtain ⟨x, rfl⟩ := hu; obtain ⟨y, rfl⟩ := hv
      simp only [Equiv.coe_fn_mk, hf_leaf]
      exact ⟨fun h ↦ (hno₂ x y h).elim, fun h ↦ (hno₁ x y h).elim⟩
    · obtain ⟨x, rfl⟩ := hu
      rw [hu₁ v hv]
      simp only [Equiv.coe_fn_mk, hf_leaf, hf_c]
      exact ⟨fun _ ↦ ha₁ x, fun _ ↦ ha₂ x⟩
    · obtain ⟨y, rfl⟩ := hv
      rw [hu₁ u hu]
      simp only [Equiv.coe_fn_mk, hf_leaf, hf_c]
      exact ⟨fun _ ↦ (ha₁ y).symm, fun _ ↦ (ha₂ y).symm⟩
    · rw [hu₁ u hu, hu₁ v hv]
      simp [hf_c]

end TreeCounting

/-! ### 2. Quartet Split Structure, Path-Disjointness, and Buneman's 4-Point Condition -/

section QuartetSplits

variable {X : Type u}

/-- Path-disjointness predicate for four taxa in a binary phylogenetic tree: the unique paths
`T[{a, b}]` and `T[{c, d}]` are vertex-disjoint. -/
def PathsDisjoint (T : BinaryPhyloTree X) (a b c d : X) : Prop :=
  Disjoint (T.isTree.pathSubgraph (T.leaf a) (T.leaf b)).verts
    (T.isTree.pathSubgraph (T.leaf c) (T.leaf d)).verts

/-- Characterization of `PathsDisjoint T a b c d`. -/
theorem pathsDisjoint_iff (T : BinaryPhyloTree X) (a b c d : X) :
    PathsDisjoint T a b c d ↔
      Disjoint (T.isTree.pathSubgraph (T.leaf a) (T.leaf b)).verts
        (T.isTree.pathSubgraph (T.leaf c) (T.leaf d)).verts :=
  Iff.rfl

/-- Any binary phylogenetic tree on a `4`-taxon set `{a, b, c, d}` has exactly two adjacent
internal vertices, each adjacent to two of the four leaves, yielding one of the three quartet
splits `ab|cd`, `ac|bd`, or `ad|bc`. -/
private theorem exists_quartet_internal_split (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : ∀ x : X, x = a ∨ x = b ∨ x = c ∨ x = d) :
    ∃ (u v : T.V), u ≠ v ∧ u ∉ Set.range T.leaf ∧ v ∉ Set.range T.leaf ∧
      (∀ w : T.V, w ∉ Set.range T.leaf → w = u ∨ w = v) ∧ T.graph.Adj u v ∧
      ((T.graph.Adj u (T.leaf a) ∧ T.graph.Adj u (T.leaf b) ∧
          T.graph.Adj v (T.leaf c) ∧ T.graph.Adj v (T.leaf d)) ∨
       (T.graph.Adj u (T.leaf a) ∧ T.graph.Adj u (T.leaf c) ∧
          T.graph.Adj v (T.leaf b) ∧ T.graph.Adj v (T.leaf d)) ∨
       (T.graph.Adj u (T.leaf a) ∧ T.graph.Adj u (T.leaf d) ∧
          T.graph.Adj v (T.leaf b) ∧ T.graph.Adj v (T.leaf c))) := by
  classical
  have := T.finite_V
  have := T.finite_X
  let _ : Fintype T.V := Fintype.ofFinite T.V
  let _ : Fintype X := Fintype.ofFinite X
  have hXset : (Finset.univ : Finset X) = {a, b, c, d} := by
    ext x; simp [huniv x]
  have hX : Fintype.card X = 4 := by
    change (Finset.univ : Finset X).card = 4
    rw [hXset, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hV : Fintype.card T.V = 6 := by
    have := T.card_V_eq; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hX] at this
    omega
  have hL : T.graph.leaves.card = 4 := by
    have himg : T.graph.leaves = Finset.univ.image T.leaf := by
      ext w
      simp only [mem_leaves_iff_ncard_eq_one, Finset.mem_image, Finset.mem_univ, true_and,
        ← T.mem_range_leaf_iff, Set.mem_range]
    rw [himg, Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ, hX]
  have hI : T.graph.internalNodes.card = 2 := by
    have := T.graph.card_leaves_add_card_internalNodes; omega
  obtain ⟨u, v, huv, hIset⟩ := Finset.card_eq_two.mp hI
  have huI : u ∈ T.graph.internalNodes := by rw [hIset]; simp
  have hvI : v ∈ T.graph.internalNodes := by rw [hIset]; simp
  have hunot : u ∉ Set.range T.leaf :=
    T.notMem_range_leaf_iff.mpr ((T.isTernary.mem_internalNodes_iff_ncard_eq_three).mp huI)
  have hvnot : v ∉ Set.range T.leaf :=
    T.notMem_range_leaf_iff.mpr ((T.isTernary.mem_internalNodes_iff_ncard_eq_three).mp hvI)
  have hallI : ∀ w : T.V, w ∉ Set.range T.leaf → w = u ∨ w = v := by
    intro w hw
    have hwI : w ∈ T.graph.internalNodes :=
      (T.isTernary.mem_internalNodes_iff_ncard_eq_three).mpr (T.notMem_range_leaf_iff.mp hw)
    rw [hIset, Finset.mem_insert, Finset.mem_singleton] at hwI
    exact hwI
  have hleaf_nbr_internal : ∀ x : X, ∀ w : T.V, T.graph.Adj (T.leaf x) w → w = u ∨ w = v := by
    intro x w hxw
    apply hallI w
    rintro ⟨y, rfl⟩
    have hdegx : T.graph.neighborSet (T.leaf x) = {T.leaf y} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf x)
      have hyz : T.leaf y = z := by
        have : T.leaf y ∈ T.graph.neighborSet (T.leaf x) := hxw
        rw [hz, Set.mem_singleton_iff] at this; exact this
      rwa [← hyz] at hz
    have hdegy : T.graph.neighborSet (T.leaf y) = {T.leaf x} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf y)
      have hxz : T.leaf x = z := by
        have : T.leaf x ∈ T.graph.neighborSet (T.leaf y) := hxw.symm
        rw [hz, Set.mem_singleton_iff] at this; exact this
      rwa [← hxz] at hz
    let p := T.isTree.uniquePath (T.leaf x) u
    have hne : T.leaf x ≠ u := fun h ↦ hunot ⟨x, h⟩
    have hp1 : p.snd = T.leaf y := by
      have hmem : p.snd ∈ T.graph.neighborSet (T.leaf x) := p.adj_snd (Walk.not_nil_of_ne hne)
      rw [hdegx, Set.mem_singleton_iff] at hmem; exact hmem
    have hp_pos : 0 < p.length := by
      rw [T.isTree.uniquePath_length_eq_dist]; exact T.isTree.connected.pos_dist_of_ne hne
    have hlen : 2 ≤ p.length := by
      by_contra hlt
      have hlen1 : p.length = 1 := by omega
      have hget : p.snd = u := by
        have := Walk.getVert_length p
        rw [hlen1] at this; exact this
      exact hunot ⟨y, hp1.symm.trans hget⟩
    have h2 : p.getVert 2 = T.leaf x := by
      have h12 : T.graph.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have hp1' : p.getVert 1 = T.leaf y := hp1
      rw [hp1'] at h12
      have hmem : p.getVert 2 ∈ T.graph.neighborSet (T.leaf y) := h12
      rw [hdegy, Set.mem_singleton_iff] at hmem; exact hmem
    have hnd := (T.isTree.uniquePath_isPath (T.leaf x) u).support_nodup
    have e0 : p.support[0]'(by rw [Walk.length_support]; omega) = T.leaf x := by simp [p]
    have e2 : p.support[2]'(by rw [Walk.length_support]; omega) = T.leaf x :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm.trans h2
    have := (List.Nodup.getElem_inj_iff hnd).mp (e0.trans e2.symm)
    omega
  have hleaf_or : ∀ x : X, (T.graph.Adj u (T.leaf x) ∧ ¬ T.graph.Adj v (T.leaf x)) ∨
      (T.graph.Adj v (T.leaf x) ∧ ¬ T.graph.Adj u (T.leaf x)) := by
    intro x
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [T.ncard_neighborSet_leaf x]; omega)
    have hwu : w = u ∨ w = v := hleaf_nbr_internal x w hw
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf x)
    rcases hwu with hw_eq | hw_eq
    · rw [hw_eq] at hw
      refine Or.inl ⟨hw.symm, fun hvx ↦ huv ?_⟩
      have h1 : u ∈ T.graph.neighborSet (T.leaf x) := hw
      have h2 : v ∈ T.graph.neighborSet (T.leaf x) := hvx.symm
      rw [hz, Set.mem_singleton_iff] at h1 h2
      exact h1.trans h2.symm
    · rw [hw_eq] at hw
      refine Or.inr ⟨hw.symm, fun hux ↦ huv ?_⟩
      have h1 : u ∈ T.graph.neighborSet (T.leaf x) := hux.symm
      have h2 : v ∈ T.graph.neighborSet (T.leaf x) := hw
      rw [hz, Set.mem_singleton_iff] at h1 h2
      exact h1.trans h2.symm
  have huv_adj : T.graph.Adj u v := by
    by_contra hno
    have hdu : (T.graph.neighborFinset u).card = 3 := by
      rw [T.graph.card_neighborFinset_eq_degree, ← T.graph.card_neighborSet_eq_degree,
        Set.fintypeCard_eq_ncard, T.notMem_range_leaf_iff.mp hunot]
    have hdv : (T.graph.neighborFinset v).card = 3 := by
      rw [T.graph.card_neighborFinset_eq_degree, ← T.graph.card_neighborSet_eq_degree,
        Set.fintypeCard_eq_ncard, T.notMem_range_leaf_iff.mp hvnot]
    have hdisj : Disjoint (T.graph.neighborFinset u) (T.graph.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [mem_neighborFinset] at hwu hwv
      have hnotL : w ∉ Set.range T.leaf := by
        rintro ⟨x, rfl⟩
        rcases hleaf_or x with ⟨-, hn⟩ | ⟨-, hn⟩
        · exact hn hwv
        · exact hn hwu
      rcases hallI w hnotL with rfl | rfl
      · exact hwu.ne rfl
      · exact hwv.ne rfl
    have hsub : T.graph.neighborFinset u ∪ T.graph.neighborFinset v ⊆ T.graph.leaves := by
      intro w hw
      rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at hw
      rw [mem_leaves_iff_ncard_eq_one, ← T.mem_range_leaf_iff]
      by_contra hnotL
      rcases hallI w hnotL with rfl | rfl
      · rcases hw with h | h
        · exact h.ne rfl
        · exact hno h.symm
      · rcases hw with h | h
        · exact hno h
        · exact h.ne rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hdu, hdv, hL] at hle
    omega
  have hcard_u : (Finset.univ.filter (fun x : X ↦ T.graph.Adj u (T.leaf x))).card = 2 := by
    have hdu : (T.graph.neighborFinset u).card = 3 := by
      rw [T.graph.card_neighborFinset_eq_degree, ← T.graph.card_neighborSet_eq_degree,
        Set.fintypeCard_eq_ncard, T.notMem_range_leaf_iff.mp hunot]
    have hvmem : v ∈ T.graph.neighborFinset u := (T.graph.mem_neighborFinset u v).mpr huv_adj
    have himg : (Finset.univ.filter (fun x : X ↦ T.graph.Adj u (T.leaf x))).image T.leaf =
        (T.graph.neighborFinset u).erase v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        mem_neighborFinset]
      constructor
      · rintro ⟨x, hux, rfl⟩
        exact ⟨fun h ↦ hvnot ⟨x, h⟩, hux⟩
      · rintro ⟨hwv, huw⟩
        by_contra hnot
        have hwL : w ∉ Set.range T.leaf := by rintro ⟨x, rfl⟩; exact hnot ⟨x, huw, rfl⟩
        rcases hallI w hwL with rfl | rfl
        · exact huw.ne rfl
        · exact hwv rfl
    rw [← Finset.card_image_of_injective _ T.leaf.injective, himg, Finset.card_erase_of_mem hvmem,
      hdu]
  have hmain : ∀ (u₀ v₀ : T.V), T.graph.Adj u₀ (T.leaf a) →
      (∀ x : X, (T.graph.Adj u₀ (T.leaf x) ∧ ¬ T.graph.Adj v₀ (T.leaf x)) ∨
        (T.graph.Adj v₀ (T.leaf x) ∧ ¬ T.graph.Adj u₀ (T.leaf x))) →
      (Finset.univ.filter (fun x : X ↦ T.graph.Adj u₀ (T.leaf x))).card = 2 →
      (T.graph.Adj u₀ (T.leaf a) ∧ T.graph.Adj u₀ (T.leaf b) ∧
          T.graph.Adj v₀ (T.leaf c) ∧ T.graph.Adj v₀ (T.leaf d)) ∨
       (T.graph.Adj u₀ (T.leaf a) ∧ T.graph.Adj u₀ (T.leaf c) ∧
          T.graph.Adj v₀ (T.leaf b) ∧ T.graph.Adj v₀ (T.leaf d)) ∨
       (T.graph.Adj u₀ (T.leaf a) ∧ T.graph.Adj u₀ (T.leaf d) ∧
          T.graph.Adj v₀ (T.leaf b) ∧ T.graph.Adj v₀ (T.leaf c)) := by
    intro u₀ v₀ hua hor hc2
    have hcard_filter : (Finset.univ.filter (fun x : X ↦ T.graph.Adj u₀ (T.leaf x))).card =
        (if T.graph.Adj u₀ (T.leaf a) then 1 else 0) +
        (if T.graph.Adj u₀ (T.leaf b) then 1 else 0) +
        (if T.graph.Adj u₀ (T.leaf c) then 1 else 0) +
        (if T.graph.Adj u₀ (T.leaf d) then 1 else 0) := by
      rw [Finset.card_filter, hXset,
        Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd]
      omega
    rcases hor b with ⟨hub, -⟩ | ⟨hvb, hnub⟩ <;>
      rcases hor c with ⟨huc, -⟩ | ⟨hvc, hnuc⟩ <;>
      rcases hor d with ⟨hud, -⟩ | ⟨hvd, hnud⟩
    · simp only [hua, hub, huc, hud, ↓reduceIte] at hcard_filter; omega
    · simp only [hua, hub, huc, hnud, ↓reduceIte] at hcard_filter; omega
    · simp only [hua, hub, hnuc, hud, ↓reduceIte] at hcard_filter; omega
    · exact Or.inl ⟨hua, hub, hvc, hvd⟩
    · simp only [hua, hnub, huc, hud, ↓reduceIte] at hcard_filter; omega
    · exact Or.inr (Or.inl ⟨hua, huc, hvb, hvd⟩)
    · exact Or.inr (Or.inr ⟨hua, hud, hvb, hvc⟩)
    · simp only [hua, hnub, hnuc, hnud, ↓reduceIte] at hcard_filter; omega
  rcases hleaf_or a with ⟨hua, -⟩ | ⟨hva, -⟩
  · exact ⟨u, v, huv, hunot, hvnot, hallI, huv_adj, hmain u v hua hleaf_or hcard_u⟩
  · have hcard_v : (Finset.univ.filter (fun x : X ↦ T.graph.Adj v (T.leaf x))).card = 2 := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : X ↦ T.graph.Adj u (T.leaf x)))
          (Finset.univ.filter (fun x : X ↦ T.graph.Adj v (T.leaf x))) := by
        rw [Finset.disjoint_left]
        intro x hxu hxv
        rw [Finset.mem_filter] at hxu hxv
        rcases hleaf_or x with ⟨-, hn⟩ | ⟨-, hn⟩
        · exact hn hxv.2
        · exact hn hxu.2
      have hunion : Finset.univ.filter (fun x : X ↦ T.graph.Adj u (T.leaf x)) ∪
          Finset.univ.filter (fun x : X ↦ T.graph.Adj v (T.leaf x)) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hleaf_or x with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, hX, hcard_u] at hsum
      omega
    exact ⟨v, u, huv.symm, hvnot, hunot, fun w hw ↦ (hallI w hw).symm, huv_adj.symm,
      hmain v u hva (fun x ↦ (hleaf_or x).symm) hcard_v⟩

/-- Construct an isomorphism `T.graph ≃g quartetTree` from explicit internal vertices `u, v`
satisfying the `ab|cd` adjacencies on a `4`-taxon binary phylogenetic tree. -/
private noncomputable def quartetTreeIsoOfInternal (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : ∀ x : X, x = a ∨ x = b ∨ x = c ∨ x = d)
    {u v : T.V} (huv : u ≠ v) (hunot : u ∉ Set.range T.leaf) (hvnot : v ∉ Set.range T.leaf)
    (hallI : ∀ w : T.V, w ∉ Set.range T.leaf → w = u ∨ w = v)
    (huv_adj : T.graph.Adj u v)
    (hua : T.graph.Adj u (T.leaf a)) (hub : T.graph.Adj u (T.leaf b))
    (hvc : T.graph.Adj v (T.leaf c)) (hvd : T.graph.Adj v (T.leaf d)) :
    {φ : T.graph ≃g SimpleGraph.quartetTree //
      φ (T.leaf a) = 2 ∧ φ (T.leaf b) = 3 ∧ φ (T.leaf c) = 4 ∧ φ (T.leaf d) = 5} := by
  classical
  have h1 : ∀ w : T.V,
      w = u ∨ w = v ∨ w = T.leaf a ∨ w = T.leaf b ∨ w = T.leaf c ∨ w = T.leaf d := by
    intro w
    by_cases hL : w ∈ Set.range T.leaf
    · obtain ⟨x, rfl⟩ := hL
      rcases huniv x with rfl | rfl | rfl | rfl <;> tauto
    · rcases hallI w hL with rfl | rfl <;> tauto
  let inv : Fin 6 → T.V
    | 0 => u
    | 1 => v
    | 2 => T.leaf a
    | 3 => T.leaf b
    | 4 => T.leaf c
    | 5 => T.leaf d
  have hinv_inj : Function.Injective inv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [inv] at hij ⊢
    all_goals first
      | exact (huv hij).elim
      | exact (huv hij.symm).elim
      | exact (hunot ⟨_, hij.symm⟩).elim
      | exact (hunot ⟨_, hij⟩).elim
      | exact (hvnot ⟨_, hij.symm⟩).elim
      | exact (hvnot ⟨_, hij⟩).elim
      | exact (hab (T.leaf.injective hij)).elim
      | exact (hab (T.leaf.injective hij).symm).elim
      | exact (hac (T.leaf.injective hij)).elim
      | exact (hac (T.leaf.injective hij).symm).elim
      | exact (had (T.leaf.injective hij)).elim
      | exact (had (T.leaf.injective hij).symm).elim
      | exact (hbc (T.leaf.injective hij)).elim
      | exact (hbc (T.leaf.injective hij).symm).elim
      | exact (hbd (T.leaf.injective hij)).elim
      | exact (hbd (T.leaf.injective hij).symm).elim
      | exact (hcd (T.leaf.injective hij)).elim
      | exact (hcd (T.leaf.injective hij).symm).elim
  have hinv_surj : Function.Surjective inv := by
    intro w
    rcases h1 w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  let eqv : Fin 6 ≃ T.V := Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩
  have hleaf_uniq : ∀ (x : X) (z : T.V), T.graph.Adj (T.leaf x) z →
      ∀ w : T.V, T.graph.Adj (T.leaf x) w → w = z := by
    intro x z hxz w hxw
    obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf x)
    have h1' : z ∈ T.graph.neighborSet (T.leaf x) := hxz
    have h2' : w ∈ T.graph.neighborSet (T.leaf x) := hxw
    rw [ht, Set.mem_singleton_iff] at h1' h2'
    exact h2'.trans h1'.symm
  have hmap : ∀ i j : Fin 6,
      T.graph.Adj (inv i) (inv j) ↔ SimpleGraph.quartetTree.Adj i j := by
    intro i j
    rw [SimpleGraph.quartetTree_def]
    fin_cases i <;> fin_cases j <;> simp only [inv, Fin.isValue]
    all_goals try exact ⟨fun h ↦ (h.ne rfl).elim, fun h ↦ absurd h (by decide)⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ huv_adj⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ huv_adj.symm⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hua⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hua.symm⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hub⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hub.symm⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hvc⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hvc.symm⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hvd⟩
    all_goals try exact ⟨fun _ ↦ by decide, fun _ ↦ hvd.symm⟩
    all_goals
      refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      first
      | exact (huv (hleaf_uniq a u hua.symm _ h.symm).symm).elim
      | exact (huv (hleaf_uniq a u hua.symm _ h).symm).elim
      | exact (huv (hleaf_uniq b u hub.symm _ h.symm).symm).elim
      | exact (huv (hleaf_uniq b u hub.symm _ h).symm).elim
      | exact (huv (hleaf_uniq c v hvc.symm _ h.symm)).elim
      | exact (huv (hleaf_uniq c v hvc.symm _ h)).elim
      | exact (huv (hleaf_uniq d v hvd.symm _ h.symm)).elim
      | exact (huv (hleaf_uniq d v hvd.symm _ h)).elim
      | exact (hunot ⟨_, (hleaf_uniq a u hua.symm _ h)⟩).elim
      | exact (hunot ⟨_, (hleaf_uniq b u hub.symm _ h)⟩).elim
      | exact (hvnot ⟨_, (hleaf_uniq c v hvc.symm _ h)⟩).elim
      | exact (hvnot ⟨_, (hleaf_uniq d v hvd.symm _ h)⟩).elim
  let ψ : SimpleGraph.quartetTree ≃g T.graph := ⟨eqv, fun {i j} ↦ hmap i j⟩
  refine ⟨ψ.symm, ?_, ?_, ?_, ?_⟩
  · exact ψ.symm_apply_eq.mpr rfl
  · exact ψ.symm_apply_eq.mpr rfl
  · exact ψ.symm_apply_eq.mpr rfl
  · exact ψ.symm_apply_eq.mpr rfl

/-- Pull back a 2-step path `i - j - k` in `quartetTree` along `φ : T.restrict Q ≃g quartetTree`
to conclude that `(φ.symm j).1.1` lies on the unique path between `(φ.symm i).1.1` and
`(φ.symm k).1.1` in `T`. -/
private theorem mem_uniquePath_of_quartet_step2 (T : BinaryPhyloTree X) {Q : Set X}
    (hQne : Q.Nonempty) (φ : T.restrict Q ≃g SimpleGraph.quartetTree) {i j k : Fin 6}
    (hij : SimpleGraph.quartetTree.Adj i j) (hjk : SimpleGraph.quartetTree.Adj j k)
    (hik : i ≠ k) :
    (φ.symm j).1.1 ∈ (T.isTree.uniquePath (φ.symm i).1.1 (φ.symm k).1.1).support := by
  have := T.finite_V
  have hTrQ := (T.isSubtree_subtree hQne).isTree
  have adj_pull : ∀ p q : Fin 6, SimpleGraph.quartetTree.Adj p q →
      (suppressDegTwo (T.subtree Q).coe).Adj (φ.symm p) (φ.symm q) := by
    intro p q hpq
    rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hpq
  have hp : (isTree_suppressDegTwo hTrQ).uniquePath (φ.symm i) (φ.symm k) =
      Walk.cons (adj_pull i j hij) (Walk.cons (adj_pull j k hjk) Walk.nil) := by
    apply ((isTree_suppressDegTwo hTrQ).uniquePath_eq_of_isPath _).symm
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
    · simp only [Walk.support_nil, List.mem_singleton]
      exact fun h ↦ hjk.ne (φ.symm.injective h)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hij.ne (φ.symm.injective h1)
      · exact hik (φ.symm.injective h2)
  have hmem : φ.symm j ∈ ((isTree_suppressDegTwo hTrQ).uniquePath (φ.symm i) (φ.symm k)).support :=
    by rw [hp]; simp
  rw [mem_support_uniquePath_suppressDegTwo_iff hTrQ] at hmem
  have hsub := T.isTree.image_val_verts_pathSubgraph_coe (T.isSubtree_subtree hQne)
    (φ.symm i).1 (φ.symm k).1
  have hval : (φ.symm j).1.1 ∈ Subtype.val '' (hTrQ.pathSubgraph (φ.symm i).1 (φ.symm k).1).verts :=
    ⟨(φ.symm j).1, (hTrQ.mem_verts_pathSubgraph_iff).mpr hmem, rfl⟩
  rwa [hsub, T.isTree.mem_verts_pathSubgraph_iff] at hval

/-- Pull back a 3-step path `i - j - k - l` in `quartetTree` along `φ : T.restrict Q ≃g quartetTree`
to conclude that `(φ.symm j).1.1` lies on the unique path between `(φ.symm i).1.1` and
`(φ.symm l).1.1` in `T`. -/
private theorem mem_uniquePath_of_quartet_step3 (T : BinaryPhyloTree X) {Q : Set X}
    (hQne : Q.Nonempty) (φ : T.restrict Q ≃g SimpleGraph.quartetTree) {i j k l : Fin 6}
    (hij : SimpleGraph.quartetTree.Adj i j) (hjk : SimpleGraph.quartetTree.Adj j k)
    (hkl : SimpleGraph.quartetTree.Adj k l) (hik : i ≠ k) (hil : i ≠ l) (hjl : j ≠ l) :
    (φ.symm j).1.1 ∈ (T.isTree.uniquePath (φ.symm i).1.1 (φ.symm l).1.1).support := by
  have := T.finite_V
  have hTrQ := (T.isSubtree_subtree hQne).isTree
  have adj_pull : ∀ p q : Fin 6, SimpleGraph.quartetTree.Adj p q →
      (suppressDegTwo (T.subtree Q).coe).Adj (φ.symm p) (φ.symm q) := by
    intro p q hpq
    rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hpq
  have hp : (isTree_suppressDegTwo hTrQ).uniquePath (φ.symm i) (φ.symm l) =
      Walk.cons (adj_pull i j hij)
        (Walk.cons (adj_pull j k hjk) (Walk.cons (adj_pull k l hkl) Walk.nil)) := by
    apply ((isTree_suppressDegTwo hTrQ).uniquePath_eq_of_isPath _).symm
    refine Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_) ?_
    · simp only [Walk.support_nil, List.mem_singleton]
      exact fun h ↦ hkl.ne (φ.symm.injective h)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hjk.ne (φ.symm.injective h1)
      · exact hjl (φ.symm.injective h2)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h1 | h2 | h3)
      · exact hij.ne (φ.symm.injective h1)
      · exact hik (φ.symm.injective h2)
      · exact hil (φ.symm.injective h3)
  have hmem : φ.symm j ∈ ((isTree_suppressDegTwo hTrQ).uniquePath (φ.symm i) (φ.symm l)).support :=
    by rw [hp]; simp
  rw [mem_support_uniquePath_suppressDegTwo_iff hTrQ] at hmem
  have hsub := T.isTree.image_val_verts_pathSubgraph_coe (T.isSubtree_subtree hQne)
    (φ.symm i).1 (φ.symm l).1
  have hval : (φ.symm j).1.1 ∈ Subtype.val '' (hTrQ.pathSubgraph (φ.symm i).1 (φ.symm l).1).verts :=
    ⟨(φ.symm j).1, (hTrQ.mem_verts_pathSubgraph_iff).mpr hmem, rfl⟩
  rwa [hsub, T.isTree.mem_verts_pathSubgraph_iff] at hval

/-- If `T.HasQuartetSplit a b c d` holds, then the paths `T[{a, b}]` and `T[{c, d}]` are
vertex-disjoint. -/
theorem BinaryPhyloTree.pathsDisjoint_of_hasQuartetSplit (T : BinaryPhyloTree X) {a b c d : X}
    (h : T.HasQuartetSplit a b c d) : PathsDisjoint T a b c d := by
  classical
  have := T.finite_V
  let _ : Fintype T.V := Fintype.ofFinite T.V
  obtain ⟨hab, hac, had, hbc, hbd, hcd, φ, hφa, hφb, hφc, hφd⟩ := T.hasQuartetSplit_iff.mp h
  let Q : Set X := {a, b, c, d}
  have hQne : Q.Nonempty := ⟨a, by simp [Q]⟩
  have hTrQ := (T.isSubtree_subtree hQne).isTree
  let qa := T.restrictLeaf Q a (by simp [Q])
  let qb := T.restrictLeaf Q b (by simp [Q])
  let qc := T.restrictLeaf Q c (by simp [Q])
  let qd := T.restrictLeaf Q d (by simp [Q])
  have hR_disj : Disjoint
      ((isTree_suppressDegTwo hTrQ).uniquePath qa qb).support.toFinset
      ((isTree_suppressDegTwo hTrQ).uniquePath qc qd).support.toFinset := by
    have hq02 : SimpleGraph.quartetTree.Adj 2 0 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq03 : SimpleGraph.quartetTree.Adj 0 3 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq14 : SimpleGraph.quartetTree.Adj 4 1 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq15 : SimpleGraph.quartetTree.Adj 1 5 := by rw [SimpleGraph.quartetTree_def]; decide
    let u := φ.symm 0
    let v := φ.symm 1
    have hau : (suppressDegTwo (T.subtree Q).coe).Adj qa u := by
      rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, hφa, φ.apply_symm_apply]; exact hq02
    have hub : (suppressDegTwo (T.subtree Q).coe).Adj u qb := by
      rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, hφb, φ.apply_symm_apply]; exact hq03
    have hcv : (suppressDegTwo (T.subtree Q).coe).Adj qc v := by
      rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, hφc, φ.apply_symm_apply]; exact hq14
    have hvd : (suppressDegTwo (T.subtree Q).coe).Adj v qd := by
      rw [← T.restrict_eq_suppressDegTwo Q, ← φ.map_rel_iff, hφd, φ.apply_symm_apply]; exact hq15
    have hpab : (isTree_suppressDegTwo hTrQ).uniquePath qa qb =
        Walk.cons hau (Walk.cons hub Walk.nil) := by
      apply ((isTree_suppressDegTwo hTrQ).uniquePath_eq_of_isPath _).symm
      refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hub.ne])) ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hau.ne h1
      · have := congrArg φ h2; rw [hφa, hφb] at this; exact absurd this (by decide)
    have hpcd : (isTree_suppressDegTwo hTrQ).uniquePath qc qd =
        Walk.cons hcv (Walk.cons hvd Walk.nil) := by
      apply ((isTree_suppressDegTwo hTrQ).uniquePath_eq_of_isPath _).symm
      refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvd.ne])) ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hcv.ne h1
      · have := congrArg φ h2; rw [hφc, hφd] at this; exact absurd this (by decide)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset, hpab, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hw1
    rw [List.mem_toFinset, hpcd, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hw2
    have hφ1 : φ w = 2 ∨ φ w = 0 ∨ φ w = 3 := by
      rcases List.mem_cons.mp hw1 with rfl | hw1'
      · exact Or.inl hφa
      · rcases List.mem_cons.mp hw1' with rfl | hw1''
        · exact Or.inr (Or.inl (φ.apply_symm_apply 0))
        · rcases List.mem_cons.mp hw1'' with rfl | hnil
          · exact Or.inr (Or.inr hφb)
          · exact absurd hnil List.not_mem_nil
    have hφ2 : φ w = 4 ∨ φ w = 1 ∨ φ w = 5 := by
      rcases List.mem_cons.mp hw2 with rfl | hw2'
      · exact Or.inl hφc
      · rcases List.mem_cons.mp hw2' with rfl | hw2''
        · exact Or.inr (Or.inl (φ.apply_symm_apply 1))
        · rcases List.mem_cons.mp hw2'' with rfl | hnil
          · exact Or.inr (Or.inr hφd)
          · exact absurd hnil List.not_mem_nil
    rcases hφ1 with h1 | h1 | h1 <;> rcases hφ2 with h2 | h2 | h2 <;>
      exact absurd (h1.symm.trans h2) (by decide)
  rw [PathsDisjoint, Set.disjoint_left]
  intro z hz1 hz2
  rw [T.isTree.mem_verts_pathSubgraph_iff] at hz1 hz2
  have hmem_Q : ∀ w, w ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support →
      w ∈ (T.subtree Q).verts := fun w hw ↦
    (T.mem_subtree_verts_iff hQne).mpr ⟨a, by simp [Q], b, by simp [Q], hw⟩
  have hmem_Q2 : ∀ w, w ∈ (T.isTree.uniquePath (T.leaf c) (T.leaf d)).support →
      w ∈ (T.subtree Q).verts := fun w hw ↦
    (T.mem_subtree_verts_iff hQne).mpr ⟨c, by simp [Q], d, by simp [Q], hw⟩
  have hcoe_supp : ∀ (x y : X) (hx : x ∈ Q) (hy : y ∈ Q) (w : (T.subtree Q).verts),
      w ∈ (hTrQ.uniquePath ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩
        ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩).support ↔
        w.1 ∈ (T.isTree.uniquePath (T.leaf x) (T.leaf y)).support := by
    intro x y hx hy w
    have hsub := T.isTree.image_val_verts_pathSubgraph_coe (T.isSubtree_subtree hQne)
      ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩
    constructor
    · intro hw
      have : w.1 ∈ Subtype.val '' (hTrQ.pathSubgraph ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩
          ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩).verts :=
        ⟨w, (hTrQ.mem_verts_pathSubgraph_iff).mpr hw, rfl⟩
      rwa [hsub, T.isTree.mem_verts_pathSubgraph_iff] at this
    · intro hw
      have : w.1 ∈ Subtype.val '' (hTrQ.pathSubgraph ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩
          ⟨T.leaf y, T.leaf_mem_subtree_verts hy⟩).verts := by
        rwa [hsub, T.isTree.mem_verts_pathSubgraph_iff]
      obtain ⟨w', hw', hw'eq⟩ := this
      have : w' = w := Subtype.ext hw'eq
      exact this ▸ (hTrQ.mem_verts_pathSubgraph_iff).mp hw'
  let Inter : Finset T.V := Finset.univ.filter fun w ↦
    w ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support ∧
    w ∈ (T.isTree.uniquePath (T.leaf c) (T.leaf d)).support
  have hInter : Inter.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1, hz2⟩⟩
  obtain ⟨w, hwI, hwmin⟩ := Inter.exists_min_image (fun y ↦ T.graph.dist (T.leaf a) y) hInter
  obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hwI).2
  have hnot_leaf : w ∉ T.leaf '' Q := by
    rintro ⟨x, hx, rfl⟩
    have hdeg1 := T.ncard_neighborSet_leaf x
    have hne_pair : ∀ u v : X, x ≠ u → x ≠ v →
        T.leaf x ∉ (T.isTree.uniquePath (T.leaf u) (T.leaf v)).support := by
      intro u v hxu hxv hmem
      obtain ⟨k, hkl, hkv⟩ := List.getElem_of_mem hmem
      let p := T.isTree.uniquePath (T.leaf u) (T.leaf v)
      have hkp : k < p.length + 1 := by simpa [Walk.length_support] using hkl
      have hkv' : p.getVert k = T.leaf x := by
        rw [← Walk.getVert_eq_support_getElem p (by omega)] at hkv; exact hkv
      have hk0 : 0 < k := by
        by_contra h0; have hk_eq : k = 0 := by omega
        rw [hk_eq, Walk.getVert_zero] at hkv'; exact hxu (T.leaf.injective hkv'.symm)
      have hkl' : k < p.length := by
        by_contra hge; have hk_eq : k = p.length := by omega
        rw [hk_eq, Walk.getVert_length] at hkv'; exact hxv (T.leaf.injective hkv'.symm)
      have haL : T.graph.Adj (T.leaf x) (p.getVert (k - 1)) := by
        rw [← hkv']; have := p.adj_getVert_succ (i := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at this; exact this.symm
      have haR : T.graph.Adj (T.leaf x) (p.getVert (k + 1)) := by
        rw [← hkv']; exact p.adj_getVert_succ hkl'
      have hneLR : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
        intro heq
        have hnd := (T.isTree.uniquePath_isPath (T.leaf u) (T.leaf v)).support_nodup
        have e1 : p.support[k - 1]'(by rw [Walk.length_support]; omega) = p.getVert (k - 1) :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        have e2 : p.support[k + 1]'(by rw [Walk.length_support]; omega) = p.getVert (k + 1) :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (heq.trans e2.symm)); omega
      have h2le : 2 ≤ (T.graph.neighborSet (T.leaf x)).ncard := by
        have hsub : ({p.getVert (k - 1), p.getVert (k + 1)} : Set T.V) ⊆
            T.graph.neighborSet (T.leaf x) := by
          intro t ht; rcases ht with rfl | rfl <;> assumption
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair hneLR] at this
      omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact hne_pair c d hac had hw2
    · exact hne_pair c d hbc hbd hw2
    · exact hne_pair a b hac.symm hbc.symm hw1
    · exact hne_pair a b had.symm hbd.symm hw1
  have hwQ : w ∈ (T.subtree Q).verts := hmem_Q w hw1
  have hw_deg3 : ((T.subtree Q).coe.neighborSet ⟨w, hwQ⟩).ncard ≠ 2 := by
    let pab := T.isTree.uniquePath (T.leaf a) (T.leaf b)
    let pcd := T.isTree.uniquePath (T.leaf c) (T.leaf d)
    obtain ⟨k1, hk1l, hk1v⟩ := List.getElem_of_mem hw1
    have hk1p : k1 < pab.length + 1 := by simpa [Walk.length_support] using hk1l
    have hk1v' : pab.getVert k1 = w := by
      rw [← Walk.getVert_eq_support_getElem pab (by omega)] at hk1v; exact hk1v
    have hk1pos : 0 < k1 := by
      by_contra h0; have hk_eq : k1 = 0 := by omega
      rw [hk_eq, Walk.getVert_zero] at hk1v'; exact hnot_leaf ⟨a, by simp [Q], hk1v'⟩
    have hk1lt : k1 < pab.length := by
      by_contra hge; have hk_eq : k1 = pab.length := by omega
      rw [hk_eq, Walk.getVert_length] at hk1v'; exact hnot_leaf ⟨b, by simp [Q], hk1v'⟩
    obtain ⟨k2, hk2l, hk2v⟩ := List.getElem_of_mem hw2
    have hk2p : k2 < pcd.length + 1 := by simpa [Walk.length_support] using hk2l
    have hk2v' : pcd.getVert k2 = w := by
      rw [← Walk.getVert_eq_support_getElem pcd (by omega)] at hk2v; exact hk2v
    have hk2pos : 0 < k2 := by
      by_contra h0; have hk_eq : k2 = 0 := by omega
      rw [hk_eq, Walk.getVert_zero] at hk2v'; exact hnot_leaf ⟨c, by simp [Q], hk2v'⟩
    have hk2lt : k2 < pcd.length := by
      by_contra hge; have hk_eq : k2 = pcd.length := by omega
      rw [hk_eq, Walk.getVert_length] at hk2v'; exact hnot_leaf ⟨d, by simp [Q], hk2v'⟩
    let prevA := pab.getVert (k1 - 1)
    let nbr1 := pcd.getVert (k2 - 1)
    let nbr2 := pcd.getVert (k2 + 1)
    have hprev_not : prevA ∉ pcd.support := by
      intro hmem
      have hprevI : prevA ∈ Inter :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pab.getVert_mem_support (k1 - 1), hmem⟩
      have hle := hwmin prevA hprevI
      have h1 := T.isTree.uniquePath_append_of_mem_support hw1
      have hlen_w : (T.isTree.uniquePath (T.leaf a) w).length = k1 := by
        have hsum_len : (T.isTree.uniquePath (T.leaf a) w).length +
            (T.isTree.uniquePath w (T.leaf b)).length = pab.length := by
          simpa [Walk.length_append, pab] using congrArg Walk.length h1
        have hgt := (T.isTree.uniquePath_isPath (T.leaf a) (T.leaf b)).support_nodup
        have heq_idx : (T.isTree.uniquePath (T.leaf a) w).length ≤ pab.length := by omega
        have hget_w : pab.getVert (T.isTree.uniquePath (T.leaf a) w).length = w := by
          change (T.isTree.uniquePath (T.leaf a) (T.leaf b)).getVert
            (T.isTree.uniquePath (T.leaf a) w).length = w
          rw [← h1, Walk.getVert_append]
          simp
        have e1 : pab.support[(T.isTree.uniquePath (T.leaf a) w).length]'(by
            rw [Walk.length_support]; omega) = w :=
          (Walk.getVert_eq_support_getElem pab heq_idx).symm.trans hget_w
        have e2 : pab.support[k1]'(by rw [Walk.length_support]; omega) = w :=
          (Walk.getVert_eq_support_getElem pab (by omega)).symm.trans hk1v'
        exact (List.Nodup.getElem_inj_iff hgt).mp (e1.trans e2.symm)
      have hget_prev : (T.isTree.uniquePath (T.leaf a) w).getVert (k1 - 1) = prevA := by
        have hgv := congrArg (fun q ↦ q.getVert (k1 - 1)) h1
        rw [Walk.getVert_append] at hgv
        have hlt_k : k1 - 1 < (T.isTree.uniquePath (T.leaf a) w).length := by omega
        simpa [hlt_k, prevA, pab] using hgv
      have hanc : T.isTree.IsAncestor (T.leaf a) prevA w := by
        rw [T.isTree.isAncestor_def, ← hget_prev]
        exact Walk.getVert_mem_support _ _
      have hne_pw : prevA ≠ w := by
        intro h
        have hnd := (T.isTree.uniquePath_isPath (T.leaf a) (T.leaf b)).support_nodup
        have e1 : pab.support[k1 - 1]'(by rw [Walk.length_support]; omega) = prevA :=
          (Walk.getVert_eq_support_getElem pab (by omega)).symm
        have e2 : pab.support[k1]'(by rw [Walk.length_support]; omega) = w :=
          (Walk.getVert_eq_support_getElem pab (by omega)).symm.trans hk1v'
        have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (h.trans e2.symm)); omega
      have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne hanc hne_pw
      rw [vertexLength_def, vertexLength_def] at hlt
      omega
    have hne1 : prevA ≠ nbr1 := fun h ↦ hprev_not (h ▸ pcd.getVert_mem_support (k2 - 1))
    have hne2 : prevA ≠ nbr2 := fun h ↦ hprev_not (h ▸ pcd.getVert_mem_support (k2 + 1))
    have hne12 : nbr1 ≠ nbr2 := by
      intro heq
      have hnd := (T.isTree.uniquePath_isPath (T.leaf c) (T.leaf d)).support_nodup
      have e1 : pcd.support[k2 - 1]'(by rw [Walk.length_support]; omega) = nbr1 :=
        (Walk.getVert_eq_support_getElem pcd (by omega)).symm
      have e2 : pcd.support[k2 + 1]'(by rw [Walk.length_support]; omega) = nbr2 :=
        (Walk.getVert_eq_support_getElem pcd (by omega)).symm
      have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (heq.trans e2.symm)); omega
    have hmP : prevA ∈ (T.subtree Q).verts := hmem_Q prevA (pab.getVert_mem_support (k1 - 1))
    have hm1 : nbr1 ∈ (T.subtree Q).verts := hmem_Q2 nbr1 (pcd.getVert_mem_support (k2 - 1))
    have hm2 : nbr2 ∈ (T.subtree Q).verts := hmem_Q2 nbr2 (pcd.getVert_mem_support (k2 + 1))
    have haP : (T.subtree Q).coe.Adj ⟨w, hwQ⟩ ⟨prevA, hmP⟩ := by
      refine (T.subtree_adj_iff hQne).mpr ⟨hwQ, hmP, ?_⟩
      change T.graph.Adj w prevA
      rw [← hk1v']
      have := pab.adj_getVert_succ (i := k1 - 1) (by omega)
      rw [show k1 - 1 + 1 = k1 by omega] at this; exact this.symm
    have ha1 : (T.subtree Q).coe.Adj ⟨w, hwQ⟩ ⟨nbr1, hm1⟩ := by
      refine (T.subtree_adj_iff hQne).mpr ⟨hwQ, hm1, ?_⟩
      change T.graph.Adj w nbr1
      rw [← hk2v']
      have := pcd.adj_getVert_succ (i := k2 - 1) (by omega)
      rw [show k2 - 1 + 1 = k2 by omega] at this; exact this.symm
    have ha2 : (T.subtree Q).coe.Adj ⟨w, hwQ⟩ ⟨nbr2, hm2⟩ := by
      refine (T.subtree_adj_iff hQne).mpr ⟨hwQ, hm2, ?_⟩
      change T.graph.Adj w nbr2
      rw [← hk2v']; exact pcd.adj_getVert_succ hk2lt
    have htriple : ({⟨prevA, hmP⟩, ⟨nbr1, hm1⟩, ⟨nbr2, hm2⟩} : Set (T.subtree Q).verts) ⊆
        (T.subtree Q).coe.neighborSet ⟨w, hwQ⟩ := by
      intro t ht; rcases ht with rfl | rfl | rfl <;> assumption
    have h3le := Set.ncard_le_ncard htriple (Set.toFinite _)
    have hcard3 : ({⟨prevA, hmP⟩, ⟨nbr1, hm1⟩, ⟨nbr2, hm2⟩} : Set (T.subtree Q).verts).ncard = 3 :=
      by rw [Set.ncard_insert_of_notMem (by simp [Subtype.ext_iff, hne1, hne2]),
        Set.ncard_pair (by simp [Subtype.ext_iff, hne12])]
    omega
  let wS : {v : (T.subtree Q).verts | ((T.subtree Q).coe.neighborSet v).ncard ≠ 2} :=
    ⟨⟨w, hwQ⟩, hw_deg3⟩
  have hm_ab : wS ∈ ((isTree_suppressDegTwo hTrQ).uniquePath qa qb).support := by
    rw [mem_support_uniquePath_suppressDegTwo_iff hTrQ]
    have hqa : qa.1 = ⟨T.leaf a, T.leaf_mem_subtree_verts (by simp [Q])⟩ :=
      Subtype.ext (T.restrictLeaf_val Q a (by simp [Q]))
    have hqb : qb.1 = ⟨T.leaf b, T.leaf_mem_subtree_verts (by simp [Q])⟩ :=
      Subtype.ext (T.restrictLeaf_val Q b (by simp [Q]))
    rw [hqa, hqb]
    exact (hcoe_supp a b (by simp [Q]) (by simp [Q]) ⟨w, hwQ⟩).mpr hw1
  have hm_cd : wS ∈ ((isTree_suppressDegTwo hTrQ).uniquePath qc qd).support := by
    rw [mem_support_uniquePath_suppressDegTwo_iff hTrQ]
    have hqc : qc.1 = ⟨T.leaf c, T.leaf_mem_subtree_verts (by simp [Q])⟩ :=
      Subtype.ext (T.restrictLeaf_val Q c (by simp [Q]))
    have hqd : qd.1 = ⟨T.leaf d, T.leaf_mem_subtree_verts (by simp [Q])⟩ :=
      Subtype.ext (T.restrictLeaf_val Q d (by simp [Q]))
    rw [hqc, hqd]
    exact (hcoe_supp c d (by simp [Q]) (by simp [Q]) ⟨w, hwQ⟩).mpr hw2
  exact Finset.disjoint_left.mp hR_disj (List.mem_toFinset.mpr hm_ab) (List.mem_toFinset.mpr hm_cd)

/-- Transport a `T.restrict Q ≃g quartetTree` isomorphism along `Q = {a, b, c, d}`. -/
private theorem hasQuartetSplit_of_iso_set (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {Q : Set X} (hQ : Q = {a, b, c, d})
    (φ : T.restrict Q ≃g SimpleGraph.quartetTree)
    (hφa : φ (T.restrictLeaf Q a (hQ ▸ by simp)) = 2)
    (hφb : φ (T.restrictLeaf Q b (hQ ▸ by simp)) = 3)
    (hφc : φ (T.restrictLeaf Q c (hQ ▸ by simp)) = 4)
    (hφd : φ (T.restrictLeaf Q d (hQ ▸ by simp)) = 5) :
    T.HasQuartetSplit a b c d := by
  subst hQ
  exact T.hasQuartetSplit_iff.mpr ⟨hab, hac, had, hbc, hbd, hcd, φ, hφa, hφb, hφc, hφd⟩

/-- Quartet trichotomy: for any four pairwise distinct taxa `a, b, c, d`, at least one of the
three quartet splits `ab|cd`, `ac|bd`, `ad|bc` holds. -/
theorem BinaryPhyloTree.exists_quartetSplit (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    T.HasQuartetSplit a b c d ∨ T.HasQuartetSplit a c b d ∨ T.HasQuartetSplit a d b c := by
  let Q : Set X := {a, b, c, d}
  have hQnt : Q.Nontrivial := ⟨a, by simp [Q], b, by simp [Q], hab⟩
  let TQ := T.restrictPhylo Q hQnt
  let qa : Q := ⟨a, by simp [Q]⟩
  let qb : Q := ⟨b, by simp [Q]⟩
  let qc : Q := ⟨c, by simp [Q]⟩
  let qd : Q := ⟨d, by simp [Q]⟩
  have h1 : qa ≠ qb := fun h ↦ hab (congrArg Subtype.val h)
  have h2 : qa ≠ qc := fun h ↦ hac (congrArg Subtype.val h)
  have h3 : qa ≠ qd := fun h ↦ had (congrArg Subtype.val h)
  have h4 : qb ≠ qc := fun h ↦ hbc (congrArg Subtype.val h)
  have h5 : qb ≠ qd := fun h ↦ hbd (congrArg Subtype.val h)
  have h6 : qc ≠ qd := fun h ↦ hcd (congrArg Subtype.val h)
  have huniv : ∀ x : Q, x = qa ∨ x = qb ∨ x = qc ∨ x = qd := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨u, v, huv, hunot, hvnot, hallI, huv_adj, hcases⟩ :=
    exists_quartet_internal_split TQ h1 h2 h3 h4 h5 h6 huniv
  rcases hcases with ⟨hua, hub, hvc, hvd⟩ | ⟨hua, huc, hvb, hvd⟩ | ⟨hua, hud, hvb, hvc⟩
  · left
    obtain ⟨φ, hφa, hφb, hφc, hφd⟩ :=
      quartetTreeIsoOfInternal TQ h1 h2 h3 h4 h5 h6 huniv huv hunot hvnot hallI huv_adj
        hua hub hvc hvd
    exact hasQuartetSplit_of_iso_set T hab hac had hbc hbd hcd rfl φ hφa hφb hφc hφd
  · right; left
    have hset : Q = {a, c, b, d} := by ext x; simp [Q]; tauto
    obtain ⟨φ, hφa, hφc, hφb, hφd⟩ :=
      quartetTreeIsoOfInternal TQ h2 h1 h3 h4.symm h6 h5
        (fun x ↦ by rcases huniv x with rfl | rfl | rfl | rfl <;> tauto)
        huv hunot hvnot hallI huv_adj hua huc hvb hvd
    exact hasQuartetSplit_of_iso_set T hac hab had hbc.symm hcd hbd hset φ hφa hφc hφb hφd
  · right; right
    have hset : Q = {a, d, b, c} := by ext x; simp [Q]; tauto
    obtain ⟨φ, hφa, hφd, hφb, hφc⟩ :=
      quartetTreeIsoOfInternal TQ h3 h1 h2 h5.symm h6.symm h4
        (fun x ↦ by rcases huniv x with rfl | rfl | rfl | rfl <;> tauto)
        huv hunot hvnot hallI huv_adj hua hud hvb hvc
    exact hasQuartetSplit_of_iso_set T had hab hac hbd.symm hcd.symm hbc hset φ hφa hφd hφb hφc

/-- Symmetry of `HasQuartetSplit` under swapping `a ↔ b`. -/
theorem BinaryPhyloTree.HasQuartetSplit.symm_left {T : BinaryPhyloTree X} {a b c d : X}
    (h : T.HasQuartetSplit a b c d) : T.HasQuartetSplit b a c d := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, φ, hφa, hφb, hφc, hφd⟩ := T.hasQuartetSplit_iff.mp h
  let swap : SimpleGraph.quartetTree ≃g SimpleGraph.quartetTree :=
    { toFun := fun i ↦ match i with | 2 => 3 | 3 => 2 | x => x
      invFun := fun i ↦ match i with | 2 => 3 | 3 => 2 | x => x
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.quartetTree_def] }
  have hset : ({a, b, c, d} : Set X) = {b, a, c, d} := by ext x; simp; tauto
  exact hasQuartetSplit_of_iso_set T hab.symm hbc hbd hac had hcd hset (φ.trans swap)
    (by simp [RelIso.trans_apply, hφb, swap])
    (by simp [RelIso.trans_apply, hφa, swap])
    (by simp [RelIso.trans_apply, hφc, swap])
    (by simp [RelIso.trans_apply, hφd, swap])

/-- Symmetry of `HasQuartetSplit` under swapping `{a, b}` with `{c, d}`. -/
theorem BinaryPhyloTree.HasQuartetSplit.symm_sides {T : BinaryPhyloTree X} {a b c d : X}
    (h : T.HasQuartetSplit a b c d) : T.HasQuartetSplit c d a b := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, φ, hφa, hφb, hφc, hφd⟩ := T.hasQuartetSplit_iff.mp h
  let swap : SimpleGraph.quartetTree ≃g SimpleGraph.quartetTree :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3
      invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.quartetTree_def] }
  have hset : ({a, b, c, d} : Set X) = {c, d, a, b} := by ext x; simp; tauto
  exact hasQuartetSplit_of_iso_set T hcd hac.symm hbc.symm had.symm hbd.symm hab hset
    (φ.trans swap)
    (by simp [RelIso.trans_apply, hφc, swap])
    (by simp [RelIso.trans_apply, hφd, swap])
    (by simp [RelIso.trans_apply, hφa, swap])
    (by simp [RelIso.trans_apply, hφb, swap])

/-- Symmetry of `HasQuartetSplit` under swapping `c ↔ d`. -/
theorem BinaryPhyloTree.HasQuartetSplit.symm_right {T : BinaryPhyloTree X} {a b c d : X}
    (h : T.HasQuartetSplit a b c d) : T.HasQuartetSplit a b d c :=
  h.symm_sides.symm_left.symm_sides

/-- If `T.HasQuartetSplit a b c d`, then `T` satisfies Buneman's 4-point strict inequality
`d(a, b) + d(c, d) < d(a, c) + d(b, d)` and cross-sum equality
`d(a, c) + d(b, d) = d(a, d) + d(b, c)`. -/
theorem BinaryPhyloTree.dist_add_dist_lt_and_cross_eq (T : BinaryPhyloTree X) {a b c d : X}
    (h : T.HasQuartetSplit a b c d) :
    T.graph.dist (T.leaf a) (T.leaf b) + T.graph.dist (T.leaf c) (T.leaf d) <
        T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d) ∧
      T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d) =
        T.graph.dist (T.leaf a) (T.leaf d) + T.graph.dist (T.leaf b) (T.leaf c) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, φ, hφa, hφb, hφc, hφd⟩ := T.hasQuartetSplit_iff.mp h
  let Q : Set X := {a, b, c, d}
  have hQne : Q.Nonempty := ⟨a, by simp [Q]⟩
  let u : T.V := (φ.symm 0).1.1
  let v : T.V := (φ.symm 1).1.1
  have huv : u ≠ v := fun heq ↦ by
    have : φ.symm 0 = φ.symm 1 := Subtype.ext (Subtype.ext heq)
    exact absurd (φ.symm.injective this) (by decide)
  have h2 : (φ.symm 2).1.1 = T.leaf a := by
    have := φ.symm_apply_eq.mpr hφa.symm; rw [this, BinaryPhyloTree.restrictLeaf_val]
  have h3 : (φ.symm 3).1.1 = T.leaf b := by
    have := φ.symm_apply_eq.mpr hφb.symm; rw [this, BinaryPhyloTree.restrictLeaf_val]
  have h4 : (φ.symm 4).1.1 = T.leaf c := by
    have := φ.symm_apply_eq.mpr hφc.symm; rw [this, BinaryPhyloTree.restrictLeaf_val]
  have h5 : (φ.symm 5).1.1 = T.leaf d := by
    have := φ.symm_apply_eq.mpr hφd.symm; rw [this, BinaryPhyloTree.restrictLeaf_val]
  have hq01 : SimpleGraph.quartetTree.Adj 0 1 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq20 : SimpleGraph.quartetTree.Adj 2 0 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq03 : SimpleGraph.quartetTree.Adj 0 3 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq30 : SimpleGraph.quartetTree.Adj 3 0 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq41 : SimpleGraph.quartetTree.Adj 4 1 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq14 : SimpleGraph.quartetTree.Adj 1 4 := by rw [SimpleGraph.quartetTree_def]; decide
  have hq15 : SimpleGraph.quartetTree.Adj 1 5 := by rw [SimpleGraph.quartetTree_def]; decide
  have hu_ab : u ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support := by
    rw [← h2, ← h3]; exact mem_uniquePath_of_quartet_step2 T hQne φ hq20 hq03 (by decide)
  have hv_cd : v ∈ (T.isTree.uniquePath (T.leaf c) (T.leaf d)).support := by
    rw [← h4, ← h5]; exact mem_uniquePath_of_quartet_step2 T hQne φ hq41 hq15 (by decide)
  have hu_ac : u ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf c)).support := by
    rw [← h2, ← h4]
    exact mem_uniquePath_of_quartet_step3 T hQne φ hq20 hq01 hq14
      (by decide) (by decide) (by decide)
  have hu_ad : u ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf d)).support := by
    rw [← h2, ← h5]
    exact mem_uniquePath_of_quartet_step3 T hQne φ hq20 hq01 hq15
      (by decide) (by decide) (by decide)
  have hu_bc : u ∈ (T.isTree.uniquePath (T.leaf b) (T.leaf c)).support := by
    rw [← h3, ← h4]
    exact mem_uniquePath_of_quartet_step3 T hQne φ hq30 hq01 hq14
      (by decide) (by decide) (by decide)
  have hu_bd : u ∈ (T.isTree.uniquePath (T.leaf b) (T.leaf d)).support := by
    rw [← h3, ← h5]
    exact mem_uniquePath_of_quartet_step3 T hQne φ hq30 hq01 hq15
      (by decide) (by decide) (by decide)
  have hv_uc : v ∈ (T.isTree.uniquePath u (T.leaf c)).support := by
    rw [← h4]; exact mem_uniquePath_of_quartet_step2 T hQne φ hq01 hq14 (by decide)
  have hv_ud : v ∈ (T.isTree.uniquePath u (T.leaf d)).support := by
    rw [← h5]; exact mem_uniquePath_of_quartet_step2 T hQne φ hq01 hq15 (by decide)
  have hd_ab := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_ab
  have hd_cd := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv_cd
  have hd_ac := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_ac
  have hd_ad := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_ad
  have hd_bc := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_bc
  have hd_bd := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_bd
  have hd_uc := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv_uc
  have hd_ud := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv_ud
  have hpos : 0 < T.graph.dist u v := T.isTree.connected.pos_dist_of_ne huv
  rw [SimpleGraph.dist_comm (u := u) (v := T.leaf b)] at hd_ab
  rw [SimpleGraph.dist_comm (u := T.leaf c) (v := v)] at hd_cd
  omega

/-- If `T.HasQuartetSplit a b c d`, then `T` satisfies Buneman's 4-point strict inequality
`d(a, b) + d(c, d) < d(a, c) + d(b, d)`. -/
theorem BinaryPhyloTree.dist_add_dist_lt_of_hasQuartetSplit (T : BinaryPhyloTree X) {a b c d : X}
    (h : T.HasQuartetSplit a b c d) :
    T.graph.dist (T.leaf a) (T.leaf b) + T.graph.dist (T.leaf c) (T.leaf d) <
      T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d) :=
  (T.dist_add_dist_lt_and_cross_eq h).1

/-- **Quartet Split Exclusivity**: `T.HasQuartetSplit a b c d` precludes `T.HasQuartetSplit a c b d`
and `T.HasQuartetSplit a d b c`. -/
theorem BinaryPhyloTree.not_hasQuartetSplit_swap (T : BinaryPhyloTree X) {a b c d : X}
    (h : T.HasQuartetSplit a b c d) :
    ¬ T.HasQuartetSplit a c b d ∧ ¬ T.HasQuartetSplit a d b c := by
  have ⟨h1, heq⟩ := T.dist_add_dist_lt_and_cross_eq h
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · have h2 := T.dist_add_dist_lt_of_hasQuartetSplit h'
    omega
  · have h2 := T.dist_add_dist_lt_of_hasQuartetSplit h'
    rw [SimpleGraph.dist_comm (u := T.leaf d) (v := T.leaf c)] at h2
    omega

/-- **Path-disjointness characterization of quartet splits**: for four pairwise distinct taxa
`a, b, c, d`, `T|_{\{a, b, c, d\}} ≅ ab|cd` iff `T[{a, b}]` and `T[{c, d}]` are vertex-disjoint. -/
theorem BinaryPhyloTree.hasQuartetSplit_iff_pathsDisjoint (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    T.HasQuartetSplit a b c d ↔ PathsDisjoint T a b c d := by
  have hmeet : ∀ {p q r s : X}, T.HasQuartetSplit p r q s → ¬ PathsDisjoint T p q r s := by
    intro p q r s hsp hdisj
    obtain ⟨-, -, -, -, -, -, φ, hφp, hφr, hφq, hφs⟩ := T.hasQuartetSplit_iff.mp hsp
    let Q : Set X := {p, r, q, s}
    have hQne : Q.Nonempty := ⟨p, by simp [Q]⟩
    have h2 : (φ.symm 2).1.1 = T.leaf p := by
      rw [φ.symm_apply_eq.mpr hφp.symm, BinaryPhyloTree.restrictLeaf_val]
    have h3 : (φ.symm 3).1.1 = T.leaf r := by
      rw [φ.symm_apply_eq.mpr hφr.symm, BinaryPhyloTree.restrictLeaf_val]
    have h4 : (φ.symm 4).1.1 = T.leaf q := by
      rw [φ.symm_apply_eq.mpr hφq.symm, BinaryPhyloTree.restrictLeaf_val]
    have h5 : (φ.symm 5).1.1 = T.leaf s := by
      rw [φ.symm_apply_eq.mpr hφs.symm, BinaryPhyloTree.restrictLeaf_val]
    have hq20 : SimpleGraph.quartetTree.Adj 2 0 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq30 : SimpleGraph.quartetTree.Adj 3 0 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq01 : SimpleGraph.quartetTree.Adj 0 1 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq14 : SimpleGraph.quartetTree.Adj 1 4 := by rw [SimpleGraph.quartetTree_def]; decide
    have hq15 : SimpleGraph.quartetTree.Adj 1 5 := by rw [SimpleGraph.quartetTree_def]; decide
    have hu1 : (φ.symm 0).1.1 ∈ (T.isTree.pathSubgraph (T.leaf p) (T.leaf q)).verts := by
      rw [T.isTree.mem_verts_pathSubgraph_iff, ← h2, ← h4]
      exact mem_uniquePath_of_quartet_step3 T hQne φ hq20 hq01 hq14
        (by decide) (by decide) (by decide)
    have hu2 : (φ.symm 0).1.1 ∈ (T.isTree.pathSubgraph (T.leaf r) (T.leaf s)).verts := by
      rw [T.isTree.mem_verts_pathSubgraph_iff, ← h3, ← h5]
      exact mem_uniquePath_of_quartet_step3 T hQne φ hq30 hq01 hq15
        (by decide) (by decide) (by decide)
    exact Set.disjoint_left.mp hdisj hu1 hu2
  refine ⟨T.pathsDisjoint_of_hasQuartetSplit, fun hdisj ↦ ?_⟩
  rcases T.exists_quartetSplit hab hac had hbc hbd hcd with h1 | h2 | h3
  · exact h1
  · exact (hmeet h2 hdisj).elim
  · have hdisj' : PathsDisjoint T a b d c := by
      simpa only [PathsDisjoint, T.isTree.pathSubgraph_symm (T.leaf c) (T.leaf d)] using hdisj
    exact (hmeet h3 hdisj').elim

/-- **Buneman's 4-point condition**: for four pairwise distinct taxa `a, b, c, d`,
`T.HasQuartetSplit a b c d` iff `d(a, b) + d(c, d) < d(a, c) + d(b, d)`. -/
theorem BinaryPhyloTree.hasQuartetSplit_iff_dist_lt (T : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    T.HasQuartetSplit a b c d ↔
      T.graph.dist (T.leaf a) (T.leaf b) + T.graph.dist (T.leaf c) (T.leaf d) <
        T.graph.dist (T.leaf a) (T.leaf c) + T.graph.dist (T.leaf b) (T.leaf d) := by
  refine ⟨T.dist_add_dist_lt_of_hasQuartetSplit, fun hlt ↦ ?_⟩
  rcases T.exists_quartetSplit hab hac had hbc hbd hcd with h1 | h2 | h3
  · exact h1
  · have hlt2 := T.dist_add_dist_lt_of_hasQuartetSplit h2; omega
  · have heq := (T.dist_add_dist_lt_and_cross_eq h3).2
    rw [SimpleGraph.dist_comm (u := T.leaf d) (v := T.leaf c)] at heq
    rw [SimpleGraph.dist_comm (u := T.leaf d) (v := T.leaf b)] at heq
    omega

/-- Two trees have isomorphic restrictions on a quartet `{a, b, c, d}` iff they induce the same
quartet split on `a, b, c, d`. -/
theorem BinaryPhyloTree.restrictIso_quartet_iff (T₁ T₂ : BinaryPhyloTree X) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    T₁.RestrictIso T₂ {a, b, c, d} ↔
      ((T₁.HasQuartetSplit a b c d ↔ T₂.HasQuartetSplit a b c d) ∧
       (T₁.HasQuartetSplit a c b d ↔ T₂.HasQuartetSplit a c b d) ∧
       (T₁.HasQuartetSplit a d b c ↔ T₂.HasQuartetSplit a d b c)) := by
  have htransfer : ∀ {T T' : BinaryPhyloTree X} {p q r s : X},
      T.RestrictIso T' {p, q, r, s} → T.HasQuartetSplit p q r s → T'.HasQuartetSplit p q r s := by
    intro T T' p q r s hiso hsp
    obtain ⟨ψ, hψ⟩ := BinaryPhyloTree.restrictIso_iff.mp hiso
    obtain ⟨h1, h2, h3, h4, h5, h6, φ, hφp, hφq, hφr, hφs⟩ := T.hasQuartetSplit_iff.mp hsp
    refine T'.hasQuartetSplit_iff.mpr ⟨h1, h2, h3, h4, h5, h6, ψ.symm.trans φ, ?_, ?_, ?_, ?_⟩
    · simp [RelIso.trans_apply, ← hψ p (by simp), hφp]
    · simp [RelIso.trans_apply, ← hψ q (by simp), hφq]
    · simp [RelIso.trans_apply, ← hψ r (by simp), hφr]
    · simp [RelIso.trans_apply, ← hψ s (by simp), hφs]
  have hset1 : ({a, c, b, d} : Set X) = {a, b, c, d} := by ext x; simp; tauto
  have hset2 : ({a, d, b, c} : Set X) = {a, b, c, d} := by ext x; simp; tauto
  constructor
  · intro hiso
    refine ⟨⟨htransfer hiso, htransfer hiso.symm⟩,
      ⟨htransfer (hset1 ▸ hiso), htransfer (hset1 ▸ hiso.symm)⟩,
      ⟨htransfer (hset2 ▸ hiso), htransfer (hset2 ▸ hiso.symm)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    have hmake : ∀ {p q r s : X} (hs : ({p, q, r, s} : Set X) = {a, b, c, d}),
        T₁.HasQuartetSplit p q r s → T₂.HasQuartetSplit p q r s →
        T₁.RestrictIso T₂ {a, b, c, d} := by
      intro p q r s hs hs1 hs2
      obtain ⟨-, -, -, -, -, -, φ₁, h1p, h1q, h1r, h1s⟩ := T₁.hasQuartetSplit_iff.mp hs1
      obtain ⟨-, -, -, -, -, -, φ₂, h2p, h2q, h2r, h2s⟩ := T₂.hasQuartetSplit_iff.mp hs2
      rw [← hs, BinaryPhyloTree.restrictIso_iff]
      refine ⟨φ₁.trans φ₂.symm, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · simp [RelIso.trans_apply, h1p, ← h2p]
      · simp [RelIso.trans_apply, h1q, ← h2q]
      · simp [RelIso.trans_apply, h1r, ← h2r]
      · simp [RelIso.trans_apply, h1s, ← h2s]
    rcases T₁.exists_quartetSplit hab hac had hbc hbd hcd with hs | hs | hs
    · exact hmake rfl hs (h1.mp hs)
    · exact hmake hset1 hs (h2.mp hs)
    · exact hmake hset2 hs (h3.mp hs)

/-- Canonical formula for `T.quartetEdges {a, b, c, d}` when `T.HasQuartetSplit a b c d`:
`ℒ({a, b, c, d}) = E(T[{a, b}]) ∪ E(T[{c, d}])`. -/
theorem BinaryPhyloTree.quartetEdges_eq_of_hasQuartetSplit (T : BinaryPhyloTree X) {a b c d : X}
    (h : T.HasQuartetSplit a b c d) :
    T.quartetEdges {a, b, c, d} = T.pathEdgeSet a b ∪ T.pathEdgeSet c d := by
  ext e
  rw [T.mem_quartetEdges_iff, Set.mem_union, T.pathEdgeSet_eq_edgeSet, T.pathEdgeSet_eq_edgeSet]
  constructor
  · rintro ⟨a', b', c', d', hQeq, hsp', he⟩
    obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := T.hasQuartetSplit_iff.mp h
    obtain ⟨ha'b', ha'c', ha'd', hb'c', hb'd', hc'd', -⟩ := T.hasQuartetSplit_iff.mp hsp'
    have hmem : ∀ x, x ∈ ({a', b', c', d'} : Set X) ↔ x ∈ ({a, b, c, d} : Set X) := fun x ↦ by
      rw [hQeq]
    have hno := T.not_hasQuartetSplit_swap h
    -- Helper: if `T.HasQuartetSplit p q r s` with `p = a` and `{p, q, r, s} = {a, b, c, d}`, then
    -- `{p, q} = {a, b}` and `{r, s} = {c, d}`.
    have hfixed : ∀ {q r s : X}, T.HasQuartetSplit a q r s →
        ({a, q, r, s} : Set X) = {a, b, c, d} →
        ({a, q} : Set X) = {a, b} ∧ ({r, s} : Set X) = {c, d} := by
      intro q r s hsp hset
      obtain ⟨haq, har, has, hqr, hqs, hrs, -⟩ := T.hasQuartetSplit_iff.mp hsp
      have hm : ∀ x, x ∈ ({a, q, r, s} : Set X) ↔ x ∈ ({a, b, c, d} : Set X) := fun x ↦ by
        rw [hset]
      have hq_in : q = a ∨ q = b ∨ q = c ∨ q = d := by simpa using (hm q).mp (by simp)
      have hr_in : r = a ∨ r = b ∨ r = c ∨ r = d := by simpa using (hm r).mp (by simp)
      have hs_in : s = a ∨ s = b ∨ s = c ∨ s = d := by simpa using (hm s).mp (by simp)
      have hpair_rem : ∀ {u v : X}, u ≠ v → u ≠ a → v ≠ a →
          (r = u ∨ r = v) → (s = u ∨ s = v) →
          (r = u ∧ s = v) ∨ (r = v ∧ s = u) := by
        intro u v _ _ _ hr' hs'
        rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
        · exact (hrs rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hrs rfl).elim
      rcases hq_in with rfl | rfl | rfl | rfl
      · exact (haq rfl).elim
      · have hr' : r = c ∨ r = d := by
          rcases hr_in with h1 | h1 | h1 | h1
          · exact (har h1.symm).elim
          · exact (hqr h1.symm).elim
          · exact Or.inl h1
          · exact Or.inr h1
        have hs' : s = c ∨ s = d := by
          rcases hs_in with h1 | h1 | h1 | h1
          · exact (has h1.symm).elim
          · exact (hqs h1.symm).elim
          · exact Or.inl h1
          · exact Or.inr h1
        rcases hpair_rem hcd hac.symm had.symm hr' hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, by ext x; simp [or_comm]⟩
      · exfalso
        have hr' : r = b ∨ r = d := by
          rcases hr_in with h1 | h1 | h1 | h1
          · exact (har h1.symm).elim
          · exact Or.inl h1
          · exact (hqr h1.symm).elim
          · exact Or.inr h1
        have hs' : s = b ∨ s = d := by
          rcases hs_in with h1 | h1 | h1 | h1
          · exact (has h1.symm).elim
          · exact Or.inl h1
          · exact (hqs h1.symm).elim
          · exact Or.inr h1
        rcases hpair_rem hbd hab.symm had.symm hr' hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno.1 hsp
        · exact hno.1 hsp.symm_right
      · exfalso
        have hr' : r = b ∨ r = c := by
          rcases hr_in with h1 | h1 | h1 | h1
          · exact (har h1.symm).elim
          · exact Or.inl h1
          · exact Or.inr h1
          · exact (hqr h1.symm).elim
        have hs' : s = b ∨ s = c := by
          rcases hs_in with h1 | h1 | h1 | h1
          · exact (has h1.symm).elim
          · exact Or.inl h1
          · exact Or.inr h1
          · exact (hqs h1.symm).elim
        rcases hpair_rem hbc hab.symm hac.symm hr' hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno.2 hsp
        · exact hno.2 hsp.symm_right
    -- Locate `a` among `{a', b', c', d'}` and reduce to `hfixed` via `symm_left`/`symm_sides`.
    have ha_in : a = a' ∨ a = b' ∨ a = c' ∨ a = d' := by simpa using (hmem a).mpr (by simp)
    rcases ha_in with rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hfixed hsp' hQeq.symm
      rwa [h1, h2] at he
    · have hset : ({a, a', c', d'} : Set X) = {a, b, c, d} := by
        rw [hQeq]; ext x; simp; tauto
      obtain ⟨h1, h2⟩ := hfixed hsp'.symm_left hset
      have h1' : ({a', a} : Set X) = {a, b} := by rw [← h1]; ext x; simp [or_comm]
      rwa [h1', h2] at he
    · have hset : ({a, d', a', b'} : Set X) = {a, b, c, d} := by
        rw [hQeq]; ext x; simp; tauto
      obtain ⟨h1, h2⟩ := hfixed hsp'.symm_sides hset
      rw [h1, h2] at he
      exact he.symm
    · have hset : ({a, c', a', b'} : Set X) = {a, b, c, d} := by
        rw [hQeq]; ext x; simp; tauto
      obtain ⟨h1, h2⟩ := hfixed hsp'.symm_sides.symm_left hset
      have h1' : ({c', a} : Set X) = {a, b} := by rw [← h1]; ext x; simp [or_comm]
      rw [h1', h2] at he
      exact he.symm
  · intro he
    exact ⟨a, b, c, d, rfl, h, he⟩

/-- Restricting a binary phylogenetic tree `T` to `Y` preserves all quartet splits on `Y`. -/
theorem BinaryPhyloTree.restrictPhylo_hasQuartetSplit_iff (T : BinaryPhyloTree X)
    {Y : Set X} (hY : Y.Nontrivial) {a b c d : Y} :
    (T.restrictPhylo Y hY).HasQuartetSplit a b c d ↔ T.HasQuartetSplit a.1 b.1 c.1 d.1 := by
  have := T.finite_V
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdist
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
    have had' : a.1 ≠ d.1 := fun h ↦ had (Subtype.ext h)
    have hbc' : b.1 ≠ c.1 := fun h ↦ hbc (Subtype.ext h)
    have hbd' : b.1 ≠ d.1 := fun h ↦ hbd (Subtype.ext h)
    have hcd' : c.1 ≠ d.1 := fun h ↦ hcd (Subtype.ext h)
    rw [(T.restrictPhylo Y hY).hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd,
      T.hasQuartetSplit_iff_pathsDisjoint hab' hac' had' hbc' hbd' hcd']
    have hTrY := (T.isSubtree_subtree hY.nonempty).isTree
    have hcoe_supp : ∀ (x y : Y) (w : (T.subtree Y).verts),
        w ∈ (hTrY.uniquePath (T.restrictLeaf Y x.1 x.2).1 (T.restrictLeaf Y y.1 y.2).1).support ↔
          w.1 ∈ (T.isTree.uniquePath (T.leaf x.1) (T.leaf y.1)).support := by
      intro x y w
      have hsub := T.isTree.image_val_verts_pathSubgraph_coe (T.isSubtree_subtree hY.nonempty)
        (T.restrictLeaf Y x.1 x.2).1 (T.restrictLeaf Y y.1 y.2).1
      constructor
      · intro hw
        have : w.1 ∈ Subtype.val '' (hTrY.pathSubgraph (T.restrictLeaf Y x.1 x.2).1
            (T.restrictLeaf Y y.1 y.2).1).verts :=
          ⟨w, (hTrY.mem_verts_pathSubgraph_iff).mpr hw, rfl⟩
        rwa [hsub, BinaryPhyloTree.restrictLeaf_val, BinaryPhyloTree.restrictLeaf_val,
          T.isTree.mem_verts_pathSubgraph_iff] at this
      · intro hw
        have : w.1 ∈ Subtype.val '' (hTrY.pathSubgraph (T.restrictLeaf Y x.1 x.2).1
            (T.restrictLeaf Y y.1 y.2).1).verts := by
          rwa [hsub, BinaryPhyloTree.restrictLeaf_val, BinaryPhyloTree.restrictLeaf_val,
            T.isTree.mem_verts_pathSubgraph_iff]
        obtain ⟨w', hw', hw'eq⟩ := this
        have : w' = w := Subtype.ext hw'eq
        exact this ▸ (hTrY.mem_verts_pathSubgraph_iff).mp hw'
    have hR_supp : ∀ (x y : Y) (w : (T.restrictPhylo Y hY).V),
        w ∈ ((T.restrictPhylo Y hY).isTree.uniquePath ((T.restrictPhylo Y hY).leaf x)
          ((T.restrictPhylo Y hY).leaf y)).support ↔
        w.1.1 ∈ (T.isTree.uniquePath (T.leaf x.1) (T.leaf y.1)).support := by
      intro x y w
      have hGeq : (T.restrictPhylo Y hY).graph = suppressDegTwo (T.subtree Y).coe :=
        T.restrict_eq_suppressDegTwo Y
      have hpath_iff : ∀ {G₁ G₂ : SimpleGraph (T.restrictPhylo Y hY).V}
          (h1 : G₁.IsTree) (h2 : G₂.IsTree) (_ : G₁ = G₂)
          (p q z : (T.restrictPhylo Y hY).V),
          z ∈ (h1.uniquePath p q).support ↔ z ∈ (h2.uniquePath p q).support := by
        rintro G₁ _ h1 h2 rfl p q z
        rfl
      have h1 := hpath_iff (T.restrictPhylo Y hY).isTree (isTree_suppressDegTwo hTrY) hGeq
        ((T.restrictPhylo Y hY).leaf x) ((T.restrictPhylo Y hY).leaf y) w
      exact h1.trans
        ((mem_support_uniquePath_suppressDegTwo_iff hTrY _ _ _).trans (hcoe_supp x y w.1))
    have hpd_down : ∀ {p q r s : Y},
        PathsDisjoint T p.1 q.1 r.1 s.1 → PathsDisjoint (T.restrictPhylo Y hY) p q r s := by
      intro p q r s hpd
      rw [PathsDisjoint, Set.disjoint_left]
      intro w hw1 hw2
      rw [(T.restrictPhylo Y hY).isTree.mem_verts_pathSubgraph_iff, hR_supp] at hw1 hw2
      exact Set.disjoint_left.mp hpd
        ((T.isTree.mem_verts_pathSubgraph_iff).mpr hw1)
        ((T.isTree.mem_verts_pathSubgraph_iff).mpr hw2)
    refine ⟨fun hdisj ↦ ?_, hpd_down⟩
    by_contra hnot
    have hsplit_not : ¬ T.HasQuartetSplit a.1 b.1 c.1 d.1 := fun hs ↦
      hnot (T.pathsDisjoint_of_hasQuartetSplit hs)
    have hsR1 : (T.restrictPhylo Y hY).HasQuartetSplit a b c d :=
      ((T.restrictPhylo Y hY).hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd).mpr hdisj
    rcases T.exists_quartetSplit hab' hac' had' hbc' hbd' hcd' with hs | hs | hs
    · exact hsplit_not hs
    · have hsR2 : (T.restrictPhylo Y hY).HasQuartetSplit a c b d :=
        ((T.restrictPhylo Y hY).hasQuartetSplit_iff_pathsDisjoint hac hab had hbc.symm hcd hbd).mpr
          (hpd_down (T.pathsDisjoint_of_hasQuartetSplit hs))
      exact ((T.restrictPhylo Y hY).not_hasQuartetSplit_swap hsR1).1 hsR2
    · have hsR2 : (T.restrictPhylo Y hY).HasQuartetSplit a d b c :=
        ((T.restrictPhylo Y hY).hasQuartetSplit_iff_pathsDisjoint had hab hac hbd.symm hcd.symm
          hbc).mpr (hpd_down (T.pathsDisjoint_of_hasQuartetSplit hs))
      exact ((T.restrictPhylo Y hY).not_hasQuartetSplit_swap hsR1).2 hsR2
  · constructor <;> intro h
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := (T.restrictPhylo Y hY).hasQuartetSplit_iff.mp h
      exact (hdist ⟨h1, h2, h3, h4, h5, h6⟩).elim
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := T.hasQuartetSplit_iff.mp h
      exact (hdist ⟨fun e ↦ h1 (congrArg Subtype.val e), fun e ↦ h2 (congrArg Subtype.val e),
        fun e ↦ h3 (congrArg Subtype.val e), fun e ↦ h4 (congrArg Subtype.val e),
        fun e ↦ h5 (congrArg Subtype.val e), fun e ↦ h6 (congrArg Subtype.val e)⟩).elim

end QuartetSplits

end Papers.arxiv_2409_08440
