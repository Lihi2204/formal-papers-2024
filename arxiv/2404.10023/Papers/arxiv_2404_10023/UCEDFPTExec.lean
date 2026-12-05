module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPT
public import Papers.arxiv_2404_10023.EdgePrep
public import Papers.arxiv_2404_10023.PolyTimeHelpers
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Executable Branching Primitives for `UCED` (`arXiv:2404.10023`, §5.3)

This module defines the executable graph-level branching primitives for the `O*(1.47^k)` FPT
algorithm for `UCED`:
- `deleteEdgesGraph` and `edgeCountNat`,
- `isInducedC4Bool` and `findInducedC4`,
- `p3PartnersList` and `findHighScoreEdge`,
together with their exact semantic equivalences with the `SimpleGraph` predicates in
`UCEDFPT.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity SimpleGraph Finset

/-! ### Section 1: Executable Edge Deletion and Edge Counting -/

/-- Delete all undirected edges listed in `del` from `G`. -/
@[expose] def deleteEdgesGraph (G : Graph) (del : List (ℕ × ℕ)) : Graph :=
  ⟨G.vertices, G.edges.filter fun e =>
    !(del.any fun d => (e.1 == d.1 && e.2 == d.2) || (e.1 == d.2 && e.2 == d.1))⟩

theorem deleteEdgesGraph_vertices (G : Graph) (del : List (ℕ × ℕ)) :
    (deleteEdgesGraph G del).vertices = G.vertices := rfl

theorem deleteEdgesGraph_edges_length_le (G : Graph) (del : List (ℕ × ℕ)) :
    (deleteEdgesGraph G del).edges.length ≤ G.edges.length :=
  List.length_filter_le _ _

theorem deleteEdgesGraph_adj_iff (G : Graph) (del : List (ℕ × ℕ)) (u v : ℕ) :
    (deleteEdgesGraph G del).toSimpleGraph.Adj u v ↔
      G.toSimpleGraph.Adj u v ∧
      ∀ d ∈ del, ¬ ((u = d.1 ∧ v = d.2) ∨ (u = d.2 ∧ v = d.1)) := by
  have hmatch : ∀ a b : ℕ,
      (del.any fun d => (a == d.1 && b == d.2) || (a == d.2 && b == d.1)) = false ↔
      ∀ d ∈ del, ¬ ((a = d.1 ∧ b = d.2) ∨ (a = d.2 ∧ b = d.1)) := by
    intro a b
    rw [List.any_eq_false]
    constructor
    · intro h d hd hcase
      have h' := h d hd
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h'
    · intro h d hd
      have h' := h d hd
      cases hb : ((a == d.1 && b == d.2) || (a == d.2 && b == d.1))
      · simp
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
        exact absurd hb h'
  simp only [deleteEdgesGraph, Graph.toSimpleGraph_adj, List.mem_filter, Bool.not_eq_true',
    hmatch]
  constructor
  · rintro ⟨hne, ⟨h1, hnot⟩ | ⟨h2, hnot⟩⟩
    · exact ⟨⟨hne, Or.inl h1⟩, hnot⟩
    · exact ⟨⟨hne, Or.inr h2⟩, fun d hd hcase =>
        hnot d hd (hcase.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩
  · rintro ⟨⟨hne, h1 | h2⟩, hnot⟩
    · exact ⟨hne, Or.inl ⟨h1, hnot⟩⟩
    · exact ⟨hne, Or.inr ⟨h2, fun d hd hcase =>
        hnot d hd (hcase.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩

/-- Exact number of undirected edges of `G.induced` (assuming `G.vertices.Nodup`). -/
@[expose] def edgeCountNat (G : Graph) : ℕ :=
  (G.vertices.flatMap fun u =>
    G.vertices.filter fun v => decide (u < v) && G.adjBool u v).length

theorem edgeCountNat_def (G : Graph) :
    edgeCountNat G =
      (G.vertices.flatMap fun u =>
        G.vertices.filter fun v => decide (u < v) && G.adjBool u v).length := rfl

theorem edgeCountNat_eq_card_edgeFinset {G : Graph} (hnd : G.vertices.Nodup) :
    edgeCountNat G = G.induced.edgeFinset.card := by
  classical
  let P : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2
  have hcardP : P.card = G.induced.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact G.induced.mem_edgeFinset.mpr hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have h1' := congrArg Subtype.val h1
        have h2' := congrArg Subtype.val h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.induced.Adj u v := G.induced.mem_edgeFinset.mp he
        have hne : u.1 ≠ v.1 := fun h => hadj.ne (Subtype.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩
  rw [← hcardP]
  let L : List (ℕ × ℕ) := G.vertices.flatMap fun u =>
    (G.vertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)
  have hlenL : edgeCountNat G = L.length := by
    unfold edgeCountNat
    dsimp only [L]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left
    intro u _; simp
  have hndL : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (hnd.filter _).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
    refine hnd.pairwise_of_forall_ne fun u _ v _ huv => ?_
    intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨b, _, heq⟩ := List.mem_map.mp hx2
    exact huv (Prod.mk.inj heq).1.symm
  rw [hlenL, ← List.toFinset_card_of_nodup hndL]
  refine (Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [List.mem_toFinset]
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    exact ⟨p.1.1, p.1.2, p.2.1, ⟨p.2.2, hp.1, hp.2⟩, rfl⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
  · intro e he
    rw [List.mem_toFinset] at he
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Graph.adjBool_eq_true_iff] at he
    obtain ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl⟩ := he
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩

theorem hasUCEDSolution_of_edgeCountNat_le {G : Graph} (hnd : G.vertices.Nodup) {k : ℕ}
    (hle : edgeCountNat G ≤ k) : HasUCEDSolution G.induced k := by
  classical
  refine ⟨G.induced.edgeFinset, fun e he => SimpleGraph.mem_edgeFinset.mp he, ?_, ?_⟩
  · rw [← edgeCountNat_eq_card_edgeFinset hnd]; exact hle
  · have hbot : G.induced.deleteEdges (G.induced.edgeFinset : Set (Sym2 {v // v ∈ G.vertices})) =
        ⊥ := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
        SimpleGraph.bot_adj, iff_false, not_and, not_not]
      intro h; exact h
    rw [hbot, isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun _ _ _ _ h => absurd h (by simp), fun u v => ?_⟩
    simp

/-- Deleting a list of edges `del` from `G` corresponds to committing to delete the subset `S` of
edges of `G.induced` matched by `del`. -/
theorem hasUCEDSolution_deleteEdgesGraph_iff {G : Graph} {del : List (ℕ × ℕ)} {k : ℕ}
    {S : Finset (Sym2 {v // v ∈ G.vertices})}
    (hS_sub : S ⊆ G.induced.edgeFinset)
    (hS_mem : ∀ u v : {w // w ∈ G.vertices}, G.induced.Adj u v →
      (s(u, v) ∈ S ↔ ∃ d ∈ del, (u.1 = d.1 ∧ v.1 = d.2) ∨ (u.1 = d.2 ∧ v.1 = d.1)))
    (hSk : S.card ≤ k) :
    HasUCEDSolution (deleteEdgesGraph G del).induced (k - S.card) ↔
      ∃ F : Finset (Sym2 {v // v ∈ G.vertices}),
        (F : Set (Sym2 {v // v ∈ G.vertices})) ⊆ G.induced.edgeSet ∧ S ⊆ F ∧ F.card ≤ k ∧
        IsUniformClusterGraph (G.induced.deleteEdges (F : Set (Sym2 {v // v ∈ G.vertices}))) := by
  classical
  let eV : {v // v ∈ (deleteEdgesGraph G del).vertices} ≃ {v // v ∈ G.vertices} :=
    Equiv.refl {v // v ∈ G.vertices}
  have hIso : (deleteEdgesGraph G del).induced ≃g
      G.induced.deleteEdges (S : Set (Sym2 {v // v ∈ G.vertices})) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        rw [SimpleGraph.deleteEdges_adj]
        change G.induced.Adj ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ ∧ s(⟨u.1, u.2⟩, ⟨v.1, v.2⟩) ∉ S ↔
          (deleteEdgesGraph G del).toSimpleGraph.Adj u.1 v.1
        rw [deleteEdgesGraph_adj_iff]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, fun d hd hmatch =>
            hnot ((hS_mem ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ hadj).mpr ⟨d, hd, hmatch⟩)⟩
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, fun hmem => ?_⟩
          obtain ⟨d, hd, hmatch⟩ := (hS_mem ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ hadj).mp hmem
          exact hnot d hd hmatch }
  have hiff : HasUCEDSolution (deleteEdgesGraph G del).induced (k - S.card) ↔
      HasUCEDSolution (G.induced.deleteEdges (S : Set (Sym2 {v // v ∈ G.vertices}))) (k - S.card) :=
    ⟨hasUCEDSolution_of_iso hIso, hasUCEDSolution_of_iso hIso.symm⟩
  rw [hiff]
  constructor
  · rintro ⟨F', hF'_sub, hF'_card, huni⟩
    have hdisj : Disjoint F' S := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hmem := hF'_sub he1
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at hmem
        exact hmem.2 he2
    refine ⟨F' ∪ S, ?_, Finset.subset_union_right, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
      · induction e using Sym2.ind with
        | _ u v =>
          have h := hF'_sub h1
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at h
          rw [SimpleGraph.mem_edgeSet]
          exact h.1
      · exact SimpleGraph.mem_edgeFinset.mp (hS_sub h2)
    · rw [Finset.card_union_of_disjoint hdisj]; omega
    · have hdel : (G.induced.deleteEdges (S : Set (Sym2 {v // v ∈ G.vertices}))).deleteEdges
          (F' : Set (Sym2 {v // v ∈ G.vertices})) =
          G.induced.deleteEdges ((F' ∪ S : Finset _) : Set (Sym2 {v // v ∈ G.vertices})) := by
        ext u v
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_union]
        tauto
      rwa [← hdel]
  · rintro ⟨F, hF_sub, hSF, hF_card, huni⟩
    refine ⟨F \ S, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨heF, heS⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp he)
      induction e using Sym2.ind with
      | _ u v =>
        have h := hF_sub heF
        rw [SimpleGraph.mem_edgeSet] at h ⊢
        exact SimpleGraph.deleteEdges_adj.mpr ⟨h, heS⟩
    · have := Finset.card_sdiff_add_card_eq_card hSF
      omega
    · have hdel : (G.induced.deleteEdges (S : Set (Sym2 {v // v ∈ G.vertices}))).deleteEdges
          ((F \ S : Finset _) : Set (Sym2 {v // v ∈ G.vertices})) =
          G.induced.deleteEdges (F : Set (Sym2 {v // v ∈ G.vertices})) := by
        ext u v
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff]
        tauto
      rwa [hdel]

/-! ### Section 2: Induced `C_4` Finder and Score-`≥ 3` Edge Finder -/

/-- Boolean test whether `(a, b, c, d)` is an induced `C_4` in `G`. -/
@[expose] def isInducedC4Bool (G : Graph) (a b c d : ℕ) : Bool :=
  (a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d) &&
  G.adjBool a b && G.adjBool b c && G.adjBool c d && G.adjBool d a &&
  !G.adjBool a c && !G.adjBool b d

/-- Find an induced `C_4` in `G` if one exists. -/
@[expose] def findInducedC4 (G : Graph) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((G.vertices.flatMap fun a =>
    G.vertices.flatMap fun b =>
    G.vertices.flatMap fun c =>
    G.vertices.map fun d => ((a, b), (c, d))).filter
    fun q => isInducedC4Bool G q.1.1 q.1.2 q.2.1 q.2.2).head?

theorem findInducedC4_some_spec {G : Graph} {a b c d : ℕ}
    (h : findInducedC4 G = some ((a, b), (c, d))) :
    ∃ (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (hc : c ∈ G.vertices) (hd : d ∈ G.vertices),
      IsInducedC4 G.induced ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ := by
  have hmem := List.mem_of_head? h
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    isInducedC4Bool, Bool.and_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff,
    Bool.not_eq_true', Graph.adjBool_eq_false_iff] at hmem
  rcases hmem with ⟨⟨a', ha', b', hb', c', hc', d', hd', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
  refine ⟨ha', hb', hc', hd',
    fun e => h1 (congrArg Subtype.val e), fun e => h2 (congrArg Subtype.val e),
    fun e => h3 (congrArg Subtype.val e), fun e => h4 (congrArg Subtype.val e),
    fun e => h5 (congrArg Subtype.val e), fun e => h6 (congrArg Subtype.val e),
    h7, h8, h9, h10, h11, h12⟩

theorem findInducedC4_none_isC4Free {G : Graph} (h : findInducedC4 G = none) :
    IsC4Free G.induced := by
  intro a b c d hc4
  rcases hc4 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hmem : ((a.1, b.1), (c.1, d.1)) ∈
      (G.vertices.flatMap fun a =>
        G.vertices.flatMap fun b =>
        G.vertices.flatMap fun c =>
        G.vertices.map fun d => ((a, b), (c, d))).filter
        fun q => isInducedC4Bool G q.1.1 q.1.2 q.2.1 q.2.2 := by
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
      isInducedC4Bool, Bool.and_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff,
      Bool.not_eq_true', Graph.adjBool_eq_false_iff]
    refine ⟨⟨a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext e)⟩,
        fun e => h3 (Subtype.ext e)⟩, fun e => h4 (Subtype.ext e)⟩,
        fun e => h5 (Subtype.ext e)⟩, fun e => h6 (Subtype.ext e)⟩,
        h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩⟩
  unfold findInducedC4 at h
  cases hl : ((G.vertices.flatMap fun a =>
      G.vertices.flatMap fun b =>
      G.vertices.flatMap fun c =>
      G.vertices.map fun d => ((a, b), (c, d))).filter
      fun q => isInducedC4Bool G q.1.1 q.1.2 q.2.1 q.2.2) with
  | nil => rw [hl] at hmem; exact List.not_mem_nil hmem
  | cons _ _ => rw [hl] at h; simp at h

/-- List of edges forming an induced `P_3` with edge `(u, v)`. -/
@[expose] def p3PartnersList (G : Graph) (u v : ℕ) : List (ℕ × ℕ) :=
  ((G.vertices.filter fun w => G.adjBool u w && (w != v) && !G.adjBool v w).map
    fun w => (u, w)) ++
  ((G.vertices.filter fun w => G.adjBool v w && (w != u) && !G.adjBool u w).map
    fun w => (v, w))

theorem p3PartnersList_spec {G : Graph} (hnd : G.vertices.Nodup)
    (u v : {x // x ∈ G.vertices}) :
    (p3PartnersList G u.1 v.1).length = edgeScore G.induced u v ∧
    ∀ x y : {w // w ∈ G.vertices}, G.induced.Adj x y →
      (s(x, y) ∈ p3PartnerEdges G.induced u v ↔
        ∃ d ∈ p3PartnersList G u.1 v.1, (x.1 = d.1 ∧ y.1 = d.2) ∨ (x.1 = d.2 ∧ y.1 = d.1)) := by
  classical
  have hlen_filt : ∀ (p : ℕ → Bool),
      (G.vertices.filter p).length =
      (Finset.univ.filter fun w : {x // x ∈ G.vertices} => p w.1 = true).card := by
    intro p
    rw [← List.toFinset_card_of_nodup (hnd.filter p)]
    refine (Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_).symm
    · intro w hw
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨w.2, (Finset.mem_filter.mp hw).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw
      rw [List.mem_toFinset, List.mem_filter] at hw
      exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, rfl⟩
  constructor
  · rw [edgeScore_eq_add]
    unfold p3PartnersList
    rw [List.length_append, List.length_map, List.length_map, hlen_filt, hlen_filt]
    congr 1
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Graph.adjBool_eq_true_iff, bne_iff_ne, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun e => h2 (congrArg Subtype.val e), h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun e => h2 (Subtype.ext e)⟩, h3⟩⟩
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Graph.adjBool_eq_true_iff, bne_iff_ne, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun e => h2 (congrArg Subtype.val e), h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun e => h2 (Subtype.ext e)⟩, h3⟩⟩
  · intro x y _
    simp only [p3PartnerEdges_def, p3PartnersList, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append, List.mem_map,
      List.mem_filter, Bool.and_eq_true, Graph.adjBool_eq_true_iff, bne_iff_ne,
      Bool.not_eq_true', Graph.adjBool_eq_false_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨w, ⟨huw, hwv, hnvw⟩, hxy⟩ | ⟨w, ⟨hvw, hwu, hnuw⟩, hxy⟩)
      · refine ⟨(u.1, w.1), Or.inl ⟨w.1, ⟨w.2, ⟨huw, fun e => hwv (Subtype.ext e)⟩, hnvw⟩, rfl⟩,
          ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · refine ⟨(v.1, w.1), Or.inr ⟨w.1, ⟨w.2, ⟨hvw, fun e => hwu (Subtype.ext e)⟩, hnuw⟩, rfl⟩,
          ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    · rintro ⟨d, (⟨w, ⟨hw, ⟨huw, hwv⟩, hnvw⟩, rfl⟩ | ⟨w, ⟨hw, ⟨hvw, hwu⟩, hnuw⟩, rfl⟩), hmatch⟩
      · left
        refine ⟨⟨w, hw⟩, ⟨huw, fun e => hwv (congrArg Subtype.val e), hnvw⟩, ?_⟩
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
      · right
        refine ⟨⟨w, hw⟩, ⟨hvw, fun e => hwu (congrArg Subtype.val e), hnuw⟩, ?_⟩
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩

/-- Find an edge `(u, v)` of `G` with `score(u, v) ≥ 3`, if one exists. -/
@[expose] def findHighScoreEdge (G : Graph) : Option (ℕ × ℕ) :=
  ((G.vertices.flatMap fun u => G.vertices.map fun v => (u, v)).filter
    fun e => decide (e.1 < e.2) && G.adjBool e.1 e.2 &&
      decide (3 ≤ (p3PartnersList G e.1 e.2).length)).head?

theorem findHighScoreEdge_some_spec {G : Graph} (hnd : G.vertices.Nodup) {u v : ℕ}
    (h : findHighScoreEdge G = some (u, v)) :
    ∃ (hu : u ∈ G.vertices) (hv : v ∈ G.vertices),
      G.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ ∧ 3 ≤ edgeScore G.induced ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hmem := List.mem_of_head? h
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hmem
  rcases hmem with ⟨⟨u', hu', v', hv', rfl, rfl⟩, ⟨_, hadj⟩, hge3⟩
  refine ⟨hu', hv', hadj, ?_⟩
  rw [← (p3PartnersList_spec hnd ⟨u', hu'⟩ ⟨v', hv'⟩).1]
  exact hge3

theorem findHighScoreEdge_none_isScoreAtMostTwo {G : Graph} (hnd : G.vertices.Nodup)
    (h : findHighScoreEdge G = none) :
    IsScoreAtMostTwo G.induced := by
  intro u v huv
  by_contra hgt
  have hge3 : 3 ≤ edgeScore G.induced u v := by omega
  have hne : u.1 ≠ v.1 := fun e => huv.ne (Subtype.ext e)
  have hmem_pair : ∀ a b : {w // w ∈ G.vertices}, a.1 < b.1 → G.induced.Adj a b →
      3 ≤ edgeScore G.induced a b → False := by
    intro a b hlt hab h3
    have hlen : 3 ≤ (p3PartnersList G a.1 b.1).length := by
      rw [(p3PartnersList_spec hnd a b).1]; exact h3
    have hmem : (a.1, b.1) ∈
        (G.vertices.flatMap fun u => G.vertices.map fun v => (u, v)).filter
          fun e => decide (e.1 < e.2) && G.adjBool e.1 e.2 &&
            decide (3 ≤ (p3PartnersList G e.1 e.2).length) := by
      simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
        Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨⟨a.1, a.2, b.1, b.2, rfl, rfl⟩, ⟨hlt, hab⟩, hlen⟩
    unfold findHighScoreEdge at h
    cases hl : ((G.vertices.flatMap fun u => G.vertices.map fun v => (u, v)).filter
        fun e => decide (e.1 < e.2) && G.adjBool e.1 e.2 &&
          decide (3 ≤ (p3PartnersList G e.1 e.2).length)) with
    | nil => rw [hl] at hmem; exact List.not_mem_nil hmem
    | cons _ _ => rw [hl] at h; simp at h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
  · exact hmem_pair u v hlt huv hge3
  · have hsym : edgeScore G.induced v u = edgeScore G.induced u v := by
      rw [edgeScore_eq_add, edgeScore_eq_add, add_comm]
    exact hmem_pair v u hgt' huv.symm (hsym ▸ hge3)

end Papers.arxiv_2404_10023
