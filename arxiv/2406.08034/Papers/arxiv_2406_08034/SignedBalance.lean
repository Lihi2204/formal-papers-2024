module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08034.Basic
public import PaperLib.Combinatorics.SignedGraph.Switching
public import PaperLib.Combinatorics.Digraph.SignedLaplacian
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Structural Balance, Walk-Sign Parity, Handshaking, and Signed Laplacians

This module bridges the matrix representations of `Papers.«arxiv-2406.08034».Basic` with
`PaperLib.Combinatorics.SignedGraph.Switching`,
`PaperLib.Combinatorics.Digraph.SignedLaplacian`, and
`TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph`, formalizing the structural balance
foundations from Sections I, II, III.A, and IV of Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.08034».simpleSignedGraph`, `Papers.«arxiv-2406.08034».isPos_of_sign`:
  canonical `SignedGraph V (Sym2 V)` and edge-sign predicate from `(G, edgeSign)`.
* `Papers.«arxiv-2406.08034».isBalanced_simpleSignedGraph_iff_isStronglyBalanced`,
  `Papers.«arxiv-2406.08034».isStronglyBalanced_iff_forall_isCycle_even_neg`: Harary's balance
  theorem (bipartition and even-negative-cycle forms).
* `Papers.«arxiv-2406.08034».isClusterable_simpleSignedGraph_iff_isWeaklyBalanced`,
  `Papers.«arxiv-2406.08034».isWeaklyBalanced_iff_forall_isCycle_ne_one_neg`: Davis's weak balance
  theorem (cluster partition and no-unique-negative-edge-cycle forms).
* `Papers.«arxiv-2406.08034».even_countP_neg_walk_iff_of_coloring`,
  `Papers.«arxiv-2406.08034».odd_countP_neg_walk_iff_of_coloring`: walk-sign parity between same-
  and opposite-cluster nodes in strongly balanced networks.
* `Papers.«arxiv-2406.08034».nodeDeg_simpleSigned_eq_degree`,
  `Papers.«arxiv-2406.08034».sum_nodeDeg_simpleSigned_eq_two_mul_card_edges`: handshaking identity
  $\sum_i k_i = 2M$.
* `Papers.«arxiv-2406.08034».absMatrix_signedAdj_eq_unsignedAdj`,
  `Papers.«arxiv-2406.08034».signedLaplacian_signedAdj_eq`,
  `Papers.«arxiv-2406.08034».signedLaplacian_signedAdj_eq_degMat_mul`,
  `Papers.«arxiv-2406.08034».isStructurallyBalanced_signedAdj_iff_stronglyBalanced`,
  `Papers.«arxiv-2406.08034».one_sub_signedTrans_mulVec_eq_zero_of_isGaugeSwitching`: signed
  Laplacian bridge $L_s = K - A_s = K(I - T_s)$ and zero-eigenvalue / gauge-switching theorem.

## Source correspondence

* `main-new.tex`, Section I (lines 92–93): `simpleSignedGraph`, `isPos_of_sign`,
  `isBalanced_simpleSignedGraph_iff_isStronglyBalanced`,
  `isStronglyBalanced_iff_forall_isCycle_even_neg`,
  `isClusterable_simpleSignedGraph_iff_isWeaklyBalanced`,
  `isWeaklyBalanced_iff_forall_isCycle_ne_one_neg`.
* `main-new.tex`, Section II (line 100): `nodeDeg_simpleSigned_eq_degree`,
  `sum_nodeDeg_simpleSigned_eq_two_mul_card_edges`.
* `main-new.tex`, Section III.A (line 172): `absMatrix_signedAdj_eq_unsignedAdj`,
  `signedLaplacian_signedAdj_eq`, `signedLaplacian_signedAdj_eq_degMat_mul`,
  `isStructurallyBalanced_signedAdj_iff_stronglyBalanced`,
  `one_sub_signedTrans_mulVec_eq_zero_of_isGaugeSwitching`.
* `main-new.tex`, Section IV (line 212): `even_countP_neg_walk_iff_of_coloring`,
  `odd_countP_neg_walk_iff_of_coloring`, `even_countP_neg_walk_iff_of_bipartition`,
  `odd_countP_neg_walk_iff_of_bipartition`.
-/

public section

open Matrix
open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2406_08034

section SimpleSignedGraph

variable {V : Type*}

/-- Canonical `SignedGraph V (Sym2 V)` induced by a simple graph `G` and symmetric edge signs
`edgeSign : Sym2 V → Graph.Sign`. -/
def simpleSignedGraph (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    SignedGraph V (Sym2 V) :=
  ⟨Graph.ofSimpleGraph G, edgeSign⟩

/-- Definitional formula for `simpleSignedGraph`. -/
lemma simpleSignedGraph_def (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    simpleSignedGraph G edgeSign = ⟨Graph.ofSimpleGraph G, edgeSign⟩ := by rfl

/-- The underlying multigraph of `simpleSignedGraph G edgeSign` is `Graph.ofSimpleGraph G`. -/
@[simp, grind =]
lemma graph_simpleSignedGraph (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedGraph G edgeSign).graph = Graph.ofSimpleGraph G := by rfl

/-- The edge-sign map of `simpleSignedGraph G edgeSign` is `edgeSign`. -/
@[simp, grind =]
lemma sign_simpleSignedGraph (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedGraph G edgeSign).sign = edgeSign := by rfl

/-- The vertex set of `simpleSignedGraph G edgeSign` is `Set.univ`. -/
theorem vertexSet_simpleSignedGraph (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    V((simpleSignedGraph G edgeSign).graph) = Set.univ := by rfl

/-- The edge set of `simpleSignedGraph G edgeSign` is `G.edgeSet`. -/
theorem edgeSet_simpleSignedGraph (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign) :
    E((simpleSignedGraph G edgeSign).graph) = G.edgeSet := by rfl

/-- Link characterization for `simpleSignedGraph G edgeSign`. -/
theorem simpleSignedGraph_isLink (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign)
    (e : Sym2 V) (x y : V) :
    (simpleSignedGraph G edgeSign).graph.IsLink e x y ↔ e = s(x, y) ∧ e ∈ G.edgeSet := by
  simp [Graph.ofSimpleGraph_isLink]

/-- Edge-positivity predicate induced by `edgeSign : Sym2 V → Graph.Sign`. -/
def isPos_of_sign (edgeSign : Sym2 V → Graph.Sign) : V → V → Prop :=
  fun u v ↦ edgeSign s(u, v) = .pos

/-- Definitional formula for `isPos_of_sign`. -/
lemma isPos_of_sign_def (edgeSign : Sym2 V → Graph.Sign) :
    isPos_of_sign edgeSign = fun u v ↦ edgeSign s(u, v) = .pos := by rfl

/-- Pointwise evaluation of `isPos_of_sign`. -/
@[simp, grind =]
lemma isPos_of_sign_apply (edgeSign : Sym2 V → Graph.Sign) (u v : V) :
    isPos_of_sign edgeSign u v ↔ edgeSign s(u, v) = .pos := by exact Iff.rfl

/-- Symmetry of `isPos_of_sign edgeSign` on all vertex pairs. -/
theorem isPos_of_sign_symm (edgeSign : Sym2 V → Graph.Sign) (u v : V) :
    isPos_of_sign edgeSign u v ↔ isPos_of_sign edgeSign v u := by
  simp [Sym2.eq_swap]

/-- Symmetry of `simpleSignedPosAdj` for the predicate `isPos_of_sign edgeSign`. -/
theorem simpleSignedPosAdj_isSymm_of_sign (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedPosAdj G (isPos_of_sign edgeSign)).IsSymm :=
  simpleSignedPosAdj_isSymm G fun _ _ _ ↦ isPos_of_sign_symm edgeSign _ _

/-- Symmetry of `simpleSignedNegAdj` for the predicate `isPos_of_sign edgeSign`. -/
theorem simpleSignedNegAdj_isSymm_of_sign (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedNegAdj G (isPos_of_sign edgeSign)).IsSymm :=
  simpleSignedNegAdj_isSymm G fun _ _ _ ↦ isPos_of_sign_symm edgeSign _ _

/-- Entrywise evaluation of `signedAdj` for `(simpleSignedPosAdj, simpleSignedNegAdj)` induced by
`edgeSign`. -/
theorem signedAdj_simpleSigned_apply (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign)
    [DecidableRel G.Adj] [DecidablePred fun u : Sym2 V ↦ edgeSign u = .pos] (i j : V) :
    signedAdj (simpleSignedPosAdj G (isPos_of_sign edgeSign))
      (simpleSignedNegAdj G (isPos_of_sign edgeSign)) i j =
      if G.Adj i j then (if edgeSign s(i, j) = .pos then 1 else -1) else 0 := by
  classical
  simp only [signedAdj_apply, simpleSignedPosAdj_def, simpleSignedNegAdj_def, Matrix.of_apply,
    isPos_of_sign_apply]
  by_cases hadj : G.Adj i j <;> by_cases hpos : edgeSign s(i, j) = .pos <;>
    simp [hadj, hpos]

/-- Symmetry of `signedAdj` when `isPos` is symmetric on adjacent pairs. -/
theorem signedAdj_simpleSigned_isSymm (G : SimpleGraph V) {isPos : V → V → Prop}
    (hsym : ∀ ⦃i j⦄, G.Adj i j → (isPos i j ↔ isPos j i)) :
    (signedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).IsSymm := by
  rw [signedAdj_def]
  exact (simpleSignedPosAdj_isSymm G hsym).sub (simpleSignedNegAdj_isSymm G hsym)

/-- Symmetry of `unsignedAdj` when `isPos` is symmetric on adjacent pairs. -/
theorem unsignedAdj_simpleSigned_isSymm (G : SimpleGraph V) {isPos : V → V → Prop}
    (hsym : ∀ ⦃i j⦄, G.Adj i j → (isPos i j ↔ isPos j i)) :
    (unsignedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).IsSymm := by
  rw [unsignedAdj_def]
  exact (simpleSignedPosAdj_isSymm G hsym).add (simpleSignedNegAdj_isSymm G hsym)

end SimpleSignedGraph

section HararyAndDavis

variable {V : Type*}

private lemma mem_same_part_iff {A B : Set V} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ) {x y : V} :
    ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ↔ (x ∈ A ↔ y ∈ A) := by
  have hx : x ∈ A ∨ x ∈ B := by rw [← Set.mem_union, hunion]; exact Set.mem_univ x
  have hy : y ∈ A ∨ y ∈ B := by rw [← Set.mem_union, hunion]; exact Set.mem_univ y
  have hd := Set.disjoint_left.mp hdisj
  tauto

private lemma mem_diff_part_iff {A B : Set V} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ) {x y : V} :
    ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ↔ ¬(x ∈ A ↔ y ∈ A) := by
  have hx : x ∈ A ∨ x ∈ B := by rw [← Set.mem_union, hunion]; exact Set.mem_univ x
  have hy : y ∈ A ∨ y ∈ B := by rw [← Set.mem_union, hunion]; exact Set.mem_univ y
  have hd := Set.disjoint_left.mp hdisj
  tauto

/-- **Harary's balance theorem (simple-graph bridge)**: `simpleSignedGraph G edgeSign` is balanced
in `SignedGraph` iff `G` is strongly balanced under `fun u v ↦ edgeSign s(u, v) = .pos`. -/
theorem isBalanced_simpleSignedGraph_iff_isStronglyBalanced (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedGraph G edgeSign).IsBalanced ↔
      IsStronglyBalanced G (fun u v ↦ edgeSign s(u, v) = .pos) := by
  rw [SignedGraph.isBalanced_iff_exists_bipartition, isStronglyBalanced_iff]
  classical
  constructor
  · rintro ⟨A, B, hdisj, hunion, hlink⟩
    rw [vertexSet_simpleSignedGraph] at hunion
    refine ⟨fun v ↦ decide (v ∈ A), fun i j hadj ↦ ?_⟩
    have hl : (simpleSignedGraph G edgeSign).graph.IsLink s(i, j) i j := by simp [hadj]
    have hhl := hlink hl
    rw [sign_simpleSignedGraph, mem_same_part_iff hdisj hunion] at hhl
    rw [hhl, decide_eq_decide]
  · rintro ⟨σ, hσ⟩
    refine ⟨{v | σ v = true}, {v | σ v = false},
      Set.disjoint_left.mpr fun v h1 h2 ↦ by simp_all,
      by ext v; cases h : σ v <;> simp [h], fun e x y hxy ↦ ?_⟩
    rw [simpleSignedGraph_isLink] at hxy
    rcases hxy with ⟨rfl, hedge⟩
    rw [sign_simpleSignedGraph, hσ (G.mem_edgeSet.mp hedge)]
    cases hx : σ x <;> cases hy : σ y <;> simp [hx, hy]

/-- **Harary's cycle-parity characterization**: `G` is strongly balanced iff every simple-graph
cycle in `G` traverses an even number of negative edges. -/
theorem isStronglyBalanced_iff_forall_isCycle_even_neg (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    IsStronglyBalanced G (fun u v ↦ edgeSign s(u, v) = .pos) ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle →
        Even (c.edges.countP fun e ↦ decide (edgeSign e = .neg)) := by
  rw [← isBalanced_simpleSignedGraph_iff_isStronglyBalanced,
    SignedGraph.isBalanced_iff_forall_isCycle, simpleSignedGraph_def]
  let Sg : SignedGraph V (Sym2 V) := ⟨Graph.ofSimpleGraph G, edgeSign⟩
  change (∀ ⦃u : V⦄ (c : Sg.graph.Walk u u), c.IsCycle → Sg.walkSign c = .pos) ↔ _
  constructor
  · intro h u c hc
    have hpos : Sg.walkSign c.toGraph = .pos :=
      h c.toGraph ((SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc)
    rw [SignedGraph.walkSign_eq_pos_iff_even_countP, SimpleGraph.Walk.edges_toGraph] at hpos
    exact hpos
  · intro h u c hc
    have hc' : c.toSimpleGraph.IsCycle :=
      (Graph.Walk.isCycle_toSimpleGraph_iff c).mpr hc
    have heven := h c.toSimpleGraph hc'
    rw [← SimpleGraph.Walk.edges_toGraph, Graph.Walk.toGraph_toSimpleGraph] at heven
    exact (SignedGraph.walkSign_eq_pos_iff_even_countP Sg c).mpr heven

private noncomputable def partitionOfColoring (c : V → ℕ) :
    Partition (Set.univ : Set V) where
  parts := {S : Set V | ∃ v : V, S = {w : V | c w = c v}}
  sSupIndep' := sSupIndep_iff_pairwiseDisjoint.mpr fun S₁ ⟨v₁, hv₁⟩ S₂ ⟨v₂, hv₂⟩ hne ↦ by
    subst hv₁; subst hv₂
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    ext z
    simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [← hw₁, hw₂]
  bot_notMem' := by
    rintro ⟨v, hv⟩
    change (∅ : Set V) = {w : V | c w = c v} at hv
    exact Set.notMem_empty v (hv.symm ▸ rfl)
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion]
    ext v
    exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ⟨{w | c w = c v}, ⟨v, rfl⟩, rfl⟩⟩

private lemma partitionOfColoring_rel_iff (c : V → ℕ) (x y : V) :
    (partitionOfColoring c).Rel x y ↔ c x = c y := by
  refine ⟨fun ⟨S, ⟨v, hv⟩, hx, hy⟩ ↦ ?_, fun hxy ↦ ⟨{w | c w = c x}, ⟨x, rfl⟩, rfl, hxy.symm⟩⟩
  subst hv
  exact hx.trans hy.symm

/-- **Davis's weak balance theorem (simple-graph bridge)**: on a finite vertex type `V`,
`simpleSignedGraph G edgeSign` is clusterable iff `G` is weakly balanced under
`fun u v ↦ edgeSign s(u, v) = .pos`. -/
theorem isClusterable_simpleSignedGraph_iff_isWeaklyBalanced [Finite V] (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    (simpleSignedGraph G edgeSign).IsClusterable ↔
      IsWeaklyBalanced G (fun u v ↦ edgeSign s(u, v) = .pos) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SignedGraph.isClusterable_def, isWeaklyBalanced_iff, simpleSignedGraph_def]
  let Sg : SignedGraph V (Sym2 V) := ⟨Graph.ofSimpleGraph G, edgeSign⟩
  change (∃ P : Partition V(Sg.graph), Sg.IsClustering P) ↔ _
  constructor
  · rintro ⟨P, hP⟩
    rw [SignedGraph.isClustering_iff_forall_isLink] at hP
    let s : Setoid V := ⟨P.Rel, fun x ↦ Partition.rel_rfl_iff.mpr (Set.mem_univ x),
      fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
    let eqv := Fintype.equivFin (Quotient s)
    refine ⟨fun v ↦ (eqv (Quotient.mk s v)).val, fun i j hadj ↦ ?_⟩
    have hl : Sg.graph.IsLink s(i, j) i j := by simp [Sg, Graph.ofSimpleGraph_isLink, hadj]
    have hlink := hP hl
    change edgeSign s(i, j) = .pos ↔ P.Rel i j at hlink
    rw [hlink]
    constructor
    · intro hrel
      exact congrArg Fin.val (congrArg eqv (Quotient.sound hrel))
    · intro hval
      exact Quotient.eq.mp (eqv.injective (Fin.ext hval))
  · rintro ⟨c, hc⟩
    refine ⟨partitionOfColoring c, SignedGraph.isClustering_iff_forall_isLink.mpr ?_⟩
    intro e x y hxy
    change (Graph.ofSimpleGraph G).IsLink e x y at hxy
    rw [Graph.ofSimpleGraph_isLink] at hxy
    rcases hxy with ⟨rfl, hedge⟩
    change edgeSign s(x, y) = .pos ↔ (partitionOfColoring c).Rel x y
    rw [partitionOfColoring_rel_iff]
    exact hc (G.mem_edgeSet.mp hedge)

/-- **Davis's cycle characterization**: on a finite vertex type `V`, `G` is weakly balanced iff
no cycle in `G` has exactly one negative edge. -/
theorem isWeaklyBalanced_iff_forall_isCycle_ne_one_neg [Finite V] (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) :
    IsWeaklyBalanced G (fun u v ↦ edgeSign s(u, v) = .pos) ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle →
        c.edges.countP (fun e ↦ decide (edgeSign e = .neg)) ≠ 1 := by
  rw [← isClusterable_simpleSignedGraph_iff_isWeaklyBalanced, SignedGraph.davis_isClusterable_iff,
    simpleSignedGraph_def]
  let Sg : SignedGraph V (Sym2 V) := ⟨Graph.ofSimpleGraph G, edgeSign⟩
  change (∀ C, ¬ Sg.IsWeaklyNegCircle C) ↔ _
  have hcount : ∀ {u : V} (c : G.Walk u u), c.IsCycle →
      ({e | e ∈ c.toGraph.edges} ∩ Sg.negEdgeSet).ncard =
        c.edges.countP (fun e ↦ decide (edgeSign e = .neg)) := by
    intro u c hc
    classical
    have htrail : c.toGraph.IsTrail := ((SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc).isTrail
    have hnodup : (c.toGraph.edges.filter fun e ↦ decide (edgeSign e = .neg)).Nodup :=
      ((Graph.Walk.isTrail_def c.toGraph).mp htrail).filter _
    have hset : ({e | e ∈ c.toGraph.edges} ∩ Sg.negEdgeSet) =
        ((c.toGraph.edges.filter fun e ↦ decide (edgeSign e = .neg)).toFinset : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SignedGraph.mem_negEdgeSet_iff,
        Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hew, _, hs⟩ ↦ ⟨hew, hs⟩,
        fun ⟨hew, hs⟩ ↦ ⟨hew, c.toGraph.edges_subset_edgeSet hew, hs⟩⟩
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
      ← List.countP_eq_length_filter, SimpleGraph.Walk.edges_toGraph]
  constructor
  · intro hno u c hc h1
    have hc' : c.toGraph.IsCycle := (SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc
    have hC : Sg.graph.IsCircle {e | e ∈ c.toGraph.edges} :=
      Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ u, c.toGraph, hc', rfl⟩
    exact hno {e | e ∈ c.toGraph.edges}
      (SignedGraph.isWeaklyNegCircle_iff_ncard.mpr ⟨hC, (hcount c hc).trans h1⟩)
  · intro hno C hC
    rw [SignedGraph.isWeaklyNegCircle_iff_ncard] at hC
    obtain ⟨u, _, c', hc', hcedges⟩ := Graph.isCircle_iff_exists_isCycle.mp hC.1
    let c := c'.toSimpleGraph
    have hc : c.IsCycle := (Graph.Walk.isCycle_toSimpleGraph_iff c').mpr hc'
    have hceq : c.toGraph = c' := Graph.Walk.toGraph_toSimpleGraph c'
    have h1 := hC.2
    rw [← hcedges, ← hceq, hcount c hc] at h1
    exact hno c hc h1

/-- Walk-sign parity under a strong-balance 2-coloring `σ : V → Bool`: a walk in `G` from `u` to
`v` contains an even number of negative edges iff `σ u = σ v`. -/
theorem even_countP_neg_walk_iff_of_coloring (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign)
    {σ : V → Bool} (hσ : ∀ ⦃i j : V⦄, G.Adj i j → (edgeSign s(i, j) = .pos ↔ σ i = σ j))
    {u v : V} (w : G.Walk u v) :
    Even (w.edges.countP fun e ↦ decide (edgeSign e = .neg)) ↔ σ u = σ v := by
  classical
  let Sg : SignedGraph V (Sym2 V) := ⟨Graph.ofSimpleGraph G, edgeSign⟩
  let X : Set V := {x | σ x = true}
  have hsw_pos : ∀ e ∈ E(Sg.graph), (Sg.switch X).sign e = .pos := by
    intro e he
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
    rw [SignedGraph.sign_switch_of_isLink hxy]
    change (Graph.ofSimpleGraph G).IsLink e x y at hxy
    rw [Graph.ofSimpleGraph_isLink] at hxy
    rcases hxy with ⟨rfl, hedge⟩
    have hpos : Sg.sign s(x, y) = .pos ↔ (x ∈ X ↔ y ∈ X) := by
      change edgeSign s(x, y) = .pos ↔ (x ∈ X ↔ y ∈ X)
      rw [hσ (G.mem_edgeSet.mp hedge)]
      cases hx : σ x <;> cases hy : σ y <;> simp [X, hx, hy]
    split_ifs with heq
    · exact hpos.mpr heq
    · cases hs : Sg.sign s(x, y)
      · exact absurd (hpos.mp hs) heq
      · rfl
  have hwalk_sw : (Sg.switch X).walkSign w.toGraph = .pos := by
    change (w.toGraph.edges.map (Sg.switch X).sign).prod = .pos
    have hmap : w.toGraph.edges.map (Sg.switch X).sign =
        List.replicate w.toGraph.edges.length Graph.Sign.pos :=
      List.eq_replicate_iff.mpr ⟨by simp, by
        rintro s hs
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        exact hsw_pos e (w.toGraph.edges_subset_edgeSet he)⟩
    rw [hmap, List.prod_replicate, ← Graph.Sign.one_eq_pos, one_pow]
  have hsw := Sg.walkSign_switch X w.toGraph
  rw [hwalk_sw] at hsw
  rw [← SimpleGraph.Walk.edges_toGraph,
    ← SignedGraph.walkSign_eq_pos_iff_even_countP Sg w.toGraph]
  cases hu : σ u <;> cases hv : σ v <;>
    simp only [X, Set.mem_ofPred_eq, hu, hv, Bool.false_eq_true, ↓reduceIte] at hsw <;>
    cases hs : Sg.walkSign w.toGraph <;>
    simp [hs] at hsw ⊢

/-- Opposite-cluster walk-sign parity under a strong-balance 2-coloring `σ : V → Bool`: a walk
from `u` to `v` contains an odd number of negative edges iff `σ u ≠ σ v`. -/
theorem odd_countP_neg_walk_iff_of_coloring (G : SimpleGraph V) (edgeSign : Sym2 V → Graph.Sign)
    {σ : V → Bool} (hσ : ∀ ⦃i j : V⦄, G.Adj i j → (edgeSign s(i, j) = .pos ↔ σ i = σ j))
    {u v : V} (w : G.Walk u v) :
    Odd (w.edges.countP fun e ↦ decide (edgeSign e = .neg)) ↔ σ u ≠ σ v := by
  rw [← Nat.not_even_iff_odd, even_countP_neg_walk_iff_of_coloring G edgeSign hσ w]

/-- Walk-sign parity under a strong-balance vertex bipartition `(A, B)`: a walk from `u` to `v`
has an even number of negative edges iff `u` and `v` lie in the same part. -/
theorem even_countP_neg_walk_iff_of_bipartition (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) {A B : Set V} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ)
    (hlink : ∀ ⦃e x y⦄, (simpleSignedGraph G edgeSign).graph.IsLink e x y →
      (edgeSign e = .pos ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)))
    {u v : V} (w : G.Walk u v) :
    Even (w.edges.countP fun e ↦ decide (edgeSign e = .neg)) ↔
      (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  classical
  let σ : V → Bool := fun x ↦ decide (x ∈ A)
  have hσ : ∀ ⦃i j : V⦄, G.Adj i j → (edgeSign s(i, j) = .pos ↔ σ i = σ j) := by
    intro i j hadj
    have hl : (simpleSignedGraph G edgeSign).graph.IsLink s(i, j) i j := by simp [hadj]
    rw [hlink hl, mem_same_part_iff hdisj hunion]
    simp [σ]
  rw [even_countP_neg_walk_iff_of_coloring G edgeSign hσ w, mem_same_part_iff hdisj hunion]
  simp [σ]

/-- Opposite-cluster walk-sign parity under a strong-balance bipartition `(A, B)`: a walk from `u`
to `v` has an odd number of negative edges iff `u` and `v` lie in different parts. -/
theorem odd_countP_neg_walk_iff_of_bipartition (G : SimpleGraph V)
    (edgeSign : Sym2 V → Graph.Sign) {A B : Set V} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Set.univ)
    (hlink : ∀ ⦃e x y⦄, (simpleSignedGraph G edgeSign).graph.IsLink e x y →
      (edgeSign e = .pos ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)))
    {u v : V} (w : G.Walk u v) :
    Odd (w.edges.countP fun e ↦ decide (edgeSign e = .neg)) ↔
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  rw [← Nat.not_even_iff_odd,
    even_countP_neg_walk_iff_of_bipartition G edgeSign hdisj hunion hlink w,
    mem_diff_part_iff hdisj hunion, mem_same_part_iff hdisj hunion]

end HararyAndDavis

section Handshaking

variable {V : Type*} [Fintype V]

/-- For a simple graph `G` with edge-sign predicate `isPos`, the matrix node degree `nodeDeg`
agrees with the combinatorial degree `G.degree i`. -/
theorem nodeDeg_simpleSigned_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (isPos : V → V → Prop) (i : V) :
    nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i = G.degree i := by
  have hsum : ∑ j : V, (simpleSignedPosAdj G isPos i j + simpleSignedNegAdj G isPos i j) =
      ∑ j : V, G.adjMatrix ℝ i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.add_apply, simpleSignedPosAdj_add_negAdj]
  rw [nodeDeg_def, hsum]
  simp_rw [SimpleGraph.adjMatrix_apply]
  rw [← Finset.sum_filter (p := fun j ↦ G.Adj i j)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp

/-- Handshaking identity $\sum_i k_i = 2 M$ relating the sum of matrix node degrees to twice the
number of edges `G.edgeFinset.card`. -/
theorem sum_nodeDeg_simpleSigned_eq_two_mul_card_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (isPos : V → V → Prop) :
    ∑ i : V, nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i =
      2 * (G.edgeFinset.card : ℝ) := by
  simp_rw [nodeDeg_simpleSigned_eq_degree]
  norm_cast
  exact G.sum_degrees_eq_twice_card_edges

end Handshaking

section SignedLaplacianBridge

variable {V : Type*}

/-- When $A_+$ and $A_-$ are nonnegative with disjoint support, `(signedAdj Apos Aneg).absMatrix`
recovers the unsigned adjacency matrix $A_u = A_+ + A_-$. -/
theorem absMatrix_signedAdj_eq_unsignedAdj {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hdisj : ∀ i j, Apos i j = 0 ∨ Aneg i j = 0) :
    (signedAdj Apos Aneg).absMatrix = unsignedAdj Apos Aneg := by
  ext i j
  simp only [Matrix.absMatrix_apply, signedAdj_apply, unsignedAdj_apply]
  rcases hdisj i j with h0 | h0
  · simp [h0, abs_of_nonneg (hneg i j)]
  · simp [h0, abs_of_nonneg (hpos i j)]

/-- The out-weight vector of `unsignedAdj Apos Aneg` equals `nodeDeg Apos Aneg`. -/
theorem outWeight_unsignedAdj_eq_nodeDeg [Fintype V] (Apos Aneg : Matrix V V ℝ) :
    (unsignedAdj Apos Aneg).outWeight = nodeDeg Apos Aneg := by
  ext i
  rw [Matrix.outWeight_def, nodeDeg_def]
  simp [unsignedAdj_apply]

/-- Signed Laplacian identity `(signedAdj Apos Aneg).signedLaplacian = K - A_s` when
$A_+, A_- \ge 0$ have disjoint support. -/
theorem signedLaplacian_signedAdj_eq [Fintype V] [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hdisj : ∀ i j, Apos i j = 0 ∨ Aneg i j = 0) :
    (signedAdj Apos Aneg).signedLaplacian = degMat Apos Aneg - signedAdj Apos Aneg := by
  rw [Matrix.signedLaplacian_def, absMatrix_signedAdj_eq_unsignedAdj hpos hneg hdisj,
    outWeight_unsignedAdj_eq_nodeDeg, degMat_def]

/-- Random-walk signed Laplacian factorization $L_s = K (I - T_s)$ when all node degrees are
nonzero. -/
theorem signedLaplacian_signedAdj_eq_degMat_mul [Fintype V] [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hdisj : ∀ i j, Apos i j = 0 ∨ Aneg i j = 0) (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) :
    (signedAdj Apos Aneg).signedLaplacian = degMat Apos Aneg * (1 - signedTrans Apos Aneg) := by
  rw [signedLaplacian_signedAdj_eq hpos hneg hdisj, Matrix.mul_sub, Matrix.mul_one,
    degMat_mul_signedTrans hk]

/-- Structural balance of `signedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)`
in `Matrix.IsStructurallyBalanced` is equivalent to `IsStronglyBalanced G isPos`. -/
theorem isStructurallyBalanced_signedAdj_iff_stronglyBalanced (G : SimpleGraph V)
    (isPos : V → V → Prop) :
    (signedAdj (simpleSignedPosAdj G isPos)
      (simpleSignedNegAdj G isPos)).IsStructurallyBalanced ↔
      IsStronglyBalanced G isPos := by
  classical
  rw [Matrix.isStructurallyBalanced_def, isStronglyBalanced_iff]
  constructor
  · rintro ⟨V₁, V₂, hdisj, hunion, h11, h22, h12, h21⟩
    refine ⟨fun v ↦ decide (v ∈ V₁), fun i j hadj ↦ ?_⟩
    have hmem : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂ := fun x ↦ by
      rw [← Set.mem_union, hunion]
      exact Set.mem_univ x
    have hdisj' := Set.disjoint_left.mp hdisj
    by_cases hp : isPos i j
    · have hval : signedAdj (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) i j = 1 := by
        simp [simpleSignedPosAdj_apply, simpleSignedNegAdj_apply, hadj, hp]
      rcases hmem i with hi₁ | hi₂ <;> rcases hmem j with hj₁ | hj₂
      · simp [hi₁, hj₁, hp]
      · exfalso
        have hle := h12 i hi₁ j hj₂
        linarith
      · exfalso
        have hle := h21 i hi₂ j hj₁
        linarith
      · simp [show i ∉ V₁ from fun h ↦ hdisj' h hi₂,
          show j ∉ V₁ from fun h ↦ hdisj' h hj₂, hp]
    · have hval : signedAdj (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) i j = -1 := by
        simp [simpleSignedPosAdj_apply, simpleSignedNegAdj_apply, hadj, hp]
      rcases hmem i with hi₁ | hi₂ <;> rcases hmem j with hj₁ | hj₂
      · exfalso
        have hge := h11 i hi₁ j hj₁
        linarith
      · simp [hi₁, show j ∉ V₁ from fun h ↦ hdisj' h hj₂, hp]
      · simp [show i ∉ V₁ from fun h ↦ hdisj' h hi₂, hj₁, hp]
      · exfalso
        have hge := h22 i hi₂ j hj₂
        linarith
  · rintro ⟨σ, hσ⟩
    refine ⟨{v | σ v = true}, {v | σ v = false},
      Set.disjoint_left.mpr fun v h1 h2 ↦ by simp_all,
      by ext v; cases h : σ v <;> simp [h], ?_, ?_, ?_, ?_⟩ <;>
      intro i hi j hj <;>
      simp only [Set.mem_ofPred_eq] at hi hj <;>
      simp only [signedAdj_apply, simpleSignedPosAdj_apply, simpleSignedNegAdj_apply] <;>
      by_cases hadj : G.Adj i j
    · have hp : isPos i j := (hσ hadj).mpr (by rw [hi, hj])
      simp [hadj, hp]
    · simp [hadj]
    · have hp : isPos i j := (hσ hadj).mpr (by rw [hi, hj])
      simp [hadj, hp]
    · simp [hadj]
    · have hp : ¬ isPos i j := by rw [hσ hadj, hi, hj]; decide
      simp [hadj, hp]
    · simp [hadj]
    · have hp : ¬ isPos i j := by rw [hσ hadj, hi, hj]; decide
      simp [hadj, hp]
    · simp [hadj]

/-- A strong-balance 2-coloring `σ : V → Bool` induces a gauge-switching sign vector
$s_v = \pm 1$ for `signedAdj`. -/
theorem isGaugeSwitching_signedAdj_of_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) {σ : V → Bool}
    (hσ : ∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ σ i = σ j)) :
    (signedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).IsGaugeSwitching
      (fun v ↦ if σ v then (1 : ℝ) else -1) := by
  classical
  refine ⟨fun v ↦ by cases hv : σ v <;> simp [hv],
    Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, signedAdj_apply, simpleSignedPosAdj_apply,
    simpleSignedNegAdj_apply]
  by_cases hadj : G.Adj i j
  · have hiff := hσ hadj
    cases hi : σ i <;> cases hj : σ j <;> simp_all
  · simp [hadj]

/-- Under a gauge switching `s` for `signedAdj`, `(1 - T_s) *ᵥ s = 0` and `T_s *ᵥ s = s`
whenever all node degrees are nonzero. -/
theorem one_sub_signedTrans_mulVec_eq_zero_of_isGaugeSwitching [Fintype V] [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hdisj : ∀ i j, Apos i j = 0 ∨ Aneg i j = 0) (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0)
    {s : V → ℝ} (hG : (signedAdj Apos Aneg).IsGaugeSwitching s) :
    (1 - signedTrans Apos Aneg) *ᵥ s = 0 ∧ signedTrans Apos Aneg *ᵥ s = s := by
  have hLs : (signedAdj Apos Aneg).signedLaplacian *ᵥ s = 0 := hG.signedLaplacian_mulVec_self
  rw [signedLaplacian_signedAdj_eq_degMat_mul hpos hneg hdisj hk, ← Matrix.mulVec_mulVec] at hLs
  have hzero : (1 - signedTrans Apos Aneg) *ᵥ s = 0 := by
    ext i
    have hi := congrFun hLs i
    simp only [degMat_def, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (hk i)
  refine ⟨hzero, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
  exact hzero.symm

/-- A strongly balanced simple graph admits a `±1` sign vector `s` in the kernel of both the
signed Laplacian $L_s$ and the random-walk signed Laplacian $I - T_s$ (when node degrees are
nonzero). -/
theorem exists_signVector_signedLaplacian_mulVec_eq_zero_of_isStronglyBalanced [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (isPos : V → V → Prop)
    (hbal : IsStronglyBalanced G isPos) :
    ∃ s : V → ℝ, Matrix.IsSignVector s ∧
      (signedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).signedLaplacian *ᵥ
        s = 0 ∧
      ((∀ i, nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i ≠ 0) →
        (1 - signedTrans (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)) *ᵥ s = 0) := by
  rw [isStronglyBalanced_iff] at hbal
  obtain ⟨σ, hσ⟩ := hbal
  let s : V → ℝ := fun v ↦ if σ v then 1 else -1
  have hG := isGaugeSwitching_signedAdj_of_coloring G isPos hσ
  refine ⟨s, hG.isSignVector, hG.signedLaplacian_mulVec_self, fun hk ↦ ?_⟩
  exact (one_sub_signedTrans_mulVec_eq_zero_of_isGaugeSwitching
    (simpleSignedPosAdj_nonneg G isPos) (simpleSignedNegAdj_nonneg G isPos)
    (simpleSigned_disjoint G isPos) hk hG).1

end SignedLaplacianBridge

end Papers.arxiv_2406_08034
