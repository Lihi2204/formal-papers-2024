module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Grašič, Chris Mouron, Andrej
   Taranenko, "The strong vertex span of trees", arXiv:2412.03266 (v1),
   https://arxiv.org/abs/2412.03266v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03266.Defs
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# The Strong Vertex and Edge Span of Trees

Main characterization theorems for the strong vertex span and strong edge span of finite trees
from Grašič, Mouron, and Taranenko (`arXiv:2412.03266v1`), Section 2, together with exact
computations on perfect binary trees and a surjective counterexample to the unguarded statement of
Lemma 2.4, under standard Lean axioms.

## Main declarations

- **Upper bound (Theorem 2.6)**: `strongVertexSpan_le_triodSize`.
- **Lower bound and tree span formula (Proposition 2.7, Corollary 2.8)**:
  `triodSize_le_strongVertexSpan`, `strongVertexSpan_eq_zero_of_subsingleton`,
  `strongVertexSpan_eq_one_of_isPathGraph`, `strongVertexSpan_eq_triodSize_of_not_isPathGraph`,
  `strongVertexSpan_eq_of_isTree`.
- **Strong edge span (Definition 2.9, Corollary 2.10)**: `IsEdgeSurjectiveWeakHom`,
  `isEdgeSurjectiveWeakHom_def`, `isEdgeSurjectiveWeakHom_iff`, `strongEdgeSpan`,
  `strongEdgeSpan_def`, `strongEdgeSpan_eq_sSup_isPathGraph`, `strongEdgeSpan_le_strongVertexSpan`,
  `isEdgeSurjectiveWeakHom_of_isTree`, `strongEdgeSpan_eq_strongVertexSpan_of_isTree`,
  `strongEdgeSpan_eq_of_isTree`.
- **Perfect binary tree witnesses and Lemma 2.4 counterexample**:
  `triodSize_perfectBinaryTree_add_two`, `strongVertexSpan_perfectBinaryTree_add_two`,
  `strongVertexSpan_perfectBinaryTree_three`,
  `not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample`.

## Source correspondence

- Section 2, Theorem 2.6: `strongVertexSpan_le_triodSize`.
- Section 2, Proposition 2.7: `triodSize_le_strongVertexSpan`.
- Section 2, Corollary 2.8: `strongVertexSpan_eq_of_isTree` and helper
  specializations.
- Section 2, Definition 2.9 and Corollary 2.10: `IsEdgeSurjectiveWeakHom`, `strongEdgeSpan`,
  `isEdgeSurjectiveWeakHom_of_isTree`, `strongEdgeSpan_eq_strongVertexSpan_of_isTree`,
  `strongEdgeSpan_eq_of_isTree`.
- Intended-domain witnesses on $BT_h$: `triodSize_perfectBinaryTree_add_two`,
  `strongVertexSpan_perfectBinaryTree_add_two`, `strongVertexSpan_perfectBinaryTree_three`,
  `not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample`.

## Formalization Notes

- As documented in `Papers/arxiv_2412_03266/Defs.lean`, Lemma 2.4 omits the
  hypothesis `B(j) ≠ A(i)`. Even for surjective weak homomorphisms into a tree with strong
  vertex span `2` (`SimpleGraph.perfectBinaryTree 3`), all stated hypotheses of Lemma 2.4 can hold
  at `A i = .root = B j` while `SwitchesWithAt` fails
  (`not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample`). The proof of Theorem 2.6
  (`strongVertexSpan_le_triodSize`) avoids this edge case by reindexing `(A, B)` along a folded
  path walk starting at a leaf `A 0 = a₀` so that the first crossing index `t̂` strictly precedes
  the first visit of `B` to `a₀`.
-/

@[expose] public section

namespace Papers.arxiv_2412_03266

open scoped SimpleGraph

/-! ### 1. Upper Bound on the Strong Vertex Span of Trees -/

section UpperBound

variable {V : Type*}

private lemma mem_uniquePath_reverse_iff {T : SimpleGraph V} (hT : T.IsTree) {x y z : V} :
    z ∈ (hT.uniquePath x y).support ↔ z ∈ (hT.uniquePath y x).support := by
  rw [← hT.uniquePath_reverse y x, SimpleGraph.Walk.support_reverse, List.mem_reverse]

private lemma mem_uniquePath_support_of_unique_adj {T : SimpleGraph V} (hT : T.IsTree)
    {a u y : V} (ha : ∀ x : V, T.Adj a x → x = u) (hy : y ≠ a) :
    u ∈ (hT.uniquePath a y).support := by
  cases hpath : hT.uniquePath a y with
  | nil => exact (hy rfl).elim
  | cons hadj q =>
    rw [← ha _ hadj]
    exact List.mem_cons_of_mem _ q.start_mem_support

private lemma mem_uniquePath_support_of_adjOrEq {T : SimpleGraph V} (hT : T.IsTree)
    {x y₁ y₂ z : V} (hadj : T.AdjOrEq y₁ y₂) (hz₂ : z ∈ (hT.uniquePath x y₂).support)
    (hz₁ : z ∉ (hT.uniquePath x y₁).support) : z = y₂ := by
  rcases SimpleGraph.adjOrEq_iff.mp hadj with h | rfl
  · by_cases hy₁ : y₁ ∈ (hT.uniquePath x y₂).support
    · have hcat : hT.uniquePath x y₂ = (hT.uniquePath x y₁).concat h :=
        hT.isAcyclic.path_concat (hT.uniquePath_isPath x y₁) (hT.uniquePath_isPath x y₂) h hy₁
      rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz₂
      exact hz₂.resolve_left hz₁
    · exfalso
      have hy₂ : y₂ ∈ (hT.uniquePath x y₁).support :=
        hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (hT.uniquePath_isPath x y₁) (hT.uniquePath_isPath x y₂) h hy₁
      have hcat : hT.uniquePath x y₁ = (hT.uniquePath x y₂).concat h.symm :=
        hT.isAcyclic.path_concat (hT.uniquePath_isPath x y₂) (hT.uniquePath_isPath x y₁)
          h.symm hy₂
      have hsub : (hT.uniquePath x y₂).support ⊆ (hT.uniquePath x y₁).support := by
        rw [hcat]; exact SimpleGraph.Walk.support_subset_support_concat _ _
      exact hz₁ (hsub hz₂)
  · exact (hz₁ hz₂).elim

private lemma exists_terminal_vertex_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ a u : V, T.Adj a u ∧ ∀ x : V, T.Adj a x → x = u := by
  have hnot : ¬ T.HasNoTerminalVertices := fun hno ↦
    (hT.infinite_of_hasNoTerminalVertices hno).false
  have hterm : ∃ a : V, T.IsTerminalVertex a := by
    by_contra hno
    push Not at hno
    exact hnot hno
  obtain ⟨a, u, hau, ha_uniq⟩ := hterm
  exact ⟨a, u, hau, ha_uniq⟩

private def foldWalkIdx (n₀ : ℕ) (p : Fin n₀) (t : ℕ) : ℕ :=
  if t ≤ p.1 then p.1 - t
  else if t ≤ p.1 + (n₀ - 1) then t - p.1
  else p.1 + 2 * (n₀ - 1) - t

private lemma foldWalkIdx_lt {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (p : Fin n₀) {t : ℕ}
    (ht : t ≤ p.1 + 2 * (n₀ - 1)) : foldWalkIdx n₀ p t < n₀ := by
  dsimp only [foldWalkIdx]
  split_ifs <;> omega

private lemma isWeakHom_foldWalkIdx {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (p : Fin n₀) :
    IsWeakHom (SimpleGraph.pathGraph (p.1 + 2 * (n₀ - 1) + 1)) (SimpleGraph.pathGraph n₀)
      (fun t ↦ ⟨foldWalkIdx n₀ p t.1, foldWalkIdx_lt (by omega) p (Nat.lt_succ_iff.mp t.2)⟩) := by
  intro u v huv
  rw [SimpleGraph.pathGraph_adj] at huv
  suffices hstep : ∀ a b : Fin (p.1 + 2 * (n₀ - 1) + 1), a.1 + 1 = b.1 →
      (SimpleGraph.pathGraph n₀).Adj
        ⟨foldWalkIdx n₀ p a.1, foldWalkIdx_lt (by omega) p (Nat.lt_succ_iff.mp a.2)⟩
        ⟨foldWalkIdx n₀ p b.1, foldWalkIdx_lt (by omega) p (Nat.lt_succ_iff.mp b.2)⟩ by
    rcases huv with h | h
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl (hstep u v h))
    · exact SimpleGraph.adjOrEq_symm (SimpleGraph.adjOrEq_iff.mpr (Or.inl (hstep v u h)))
  intro a b hab
  rw [SimpleGraph.pathGraph_adj]
  have ha : a.1 < p.1 + 2 * (n₀ - 1) := by omega
  have hb : b.1 ≤ p.1 + 2 * (n₀ - 1) := by omega
  dsimp only [foldWalkIdx]
  split_ifs <;> omega

private lemma exists_leaf_anchored_walks [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 2 ≤ k) (hspan : k = T.strongVertexSpan) :
    ∃ (m m₁ : ℕ) (A B : Fin (m + 1) → V) (a₀ u₀ : V),
      m₁ ≤ m ∧
      T.Adj a₀ u₀ ∧ (∀ x : V, T.Adj a₀ x → x = u₀) ∧
      IsSurjectiveWeakHom (SimpleGraph.pathGraph (m + 1)) T A ∧
      IsSurjectiveWeakHom (SimpleGraph.pathGraph (m + 1)) T B ∧
      (∀ t : Fin (m + 1), k ≤ T.dist (A t) (B t)) ∧
      A ⟨0, Nat.zero_lt_succ m⟩ = a₀ ∧
      (∀ y : V, ∃ t : Fin (m + 1), t.1 ≤ m₁ ∧ B t = y) ∧
      (∀ y : V, ∃ t : Fin (m + 1), m₁ ≤ t.1 ∧ A t = y) := by
  obtain ⟨n₀, A₀, B₀, hn₀, hA₀, hB₀, hmin₀⟩ :=
    exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan hT.connected
  have hdist₀ : ∀ i : Fin n₀, k ≤ T.dist (A₀ i) (B₀ i) := fun i ↦ by
    rw [hspan, ← hmin₀]; exact T.pairDistMin_le A₀ B₀ i
  have hntV : Nontrivial V := by
    let i₀ : Fin n₀ := ⟨0, hn₀⟩
    obtain ⟨j₀, hj₀⟩ := hB₀.surjective (A₀ i₀)
    have hne : j₀ ≠ i₀ := fun heq ↦ by
      have hd := hdist₀ i₀; rw [← hj₀, heq, SimpleGraph.dist_self] at hd; omega
    exact ⟨⟨B₀ i₀, B₀ j₀, fun heq ↦ by
      have hd := hdist₀ i₀; rw [← hj₀, heq, SimpleGraph.dist_self] at hd; omega⟩⟩
  have hn₀2 : 2 ≤ n₀ := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    obtain ⟨ix, rfl⟩ := hA₀.surjective x; obtain ⟨iy, rfl⟩ := hA₀.surjective y
    have hne : ix ≠ iy := fun h ↦ hxy (congrArg A₀ h)
    omega
  obtain ⟨a₀, u₀, hau₀, ha_uniq⟩ := exists_terminal_vertex_of_isTree hT
  obtain ⟨p, hp⟩ := hA₀.surjective a₀
  let m₁ : ℕ := p.1 + (n₀ - 1)
  let m : ℕ := p.1 + 2 * (n₀ - 1)
  let idx : Fin (m + 1) → Fin n₀ :=
    fun t ↦ ⟨foldWalkIdx n₀ p t.1, foldWalkIdx_lt hn₀ p (Nat.lt_succ_iff.mp t.2)⟩
  have hidx_weak : IsWeakHom (SimpleGraph.pathGraph (m + 1)) (SimpleGraph.pathGraph n₀) idx :=
    isWeakHom_foldWalkIdx hn₀2 p
  have hidx_left : ∀ x : Fin n₀, ∃ t : Fin (m + 1), t.1 ≤ m₁ ∧ idx t = x := fun x ↦ by
    refine ⟨⟨p.1 + x.1, by omega⟩, by dsimp [m₁]; omega, Fin.ext ?_⟩
    dsimp [idx, foldWalkIdx]
    split_ifs <;> omega
  have hidx_right : ∀ x : Fin n₀, ∃ t : Fin (m + 1), m₁ ≤ t.1 ∧ idx t = x := fun x ↦ by
    refine ⟨⟨m₁ + (n₀ - 1 - x.1), by dsimp [m, m₁]; omega⟩, by dsimp [m₁]; omega, Fin.ext ?_⟩
    dsimp [idx, foldWalkIdx, m, m₁]
    split_ifs <;> omega
  have hidx_surj : Function.Surjective idx := fun x ↦
    let ⟨t, _, ht⟩ := hidx_left x; ⟨t, ht⟩
  have hidx_ss :
      IsSurjectiveWeakHom (SimpleGraph.pathGraph (m + 1)) (SimpleGraph.pathGraph n₀) idx :=
    ⟨hidx_weak, hidx_surj⟩
  refine ⟨m, m₁, A₀ ∘ idx, B₀ ∘ idx, a₀, u₀, by dsimp [m, m₁]; omega, hau₀, ha_uniq,
    hA₀.comp hidx_ss, hB₀.comp hidx_ss, fun t ↦ hdist₀ (idx t), ?_, ?_, ?_⟩
  · dsimp [idx, foldWalkIdx]; simp [hp]
  · intro y; obtain ⟨x, hx⟩ := hB₀.surjective y; obtain ⟨t, ht, rfl⟩ := hidx_left x
    exact ⟨t, ht, hx⟩
  · intro y; obtain ⟨x, hx⟩ := hA₀.surjective y; obtain ⟨t, ht, rfl⟩ := hidx_right x
    exact ⟨t, ht, hx⟩

private lemma attaining_reach_is_terminal [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v B : V} {C : DeletedComponent T v} (hB_mem : B ∈ C.verts) (hB_dist : T.dist v B = C.reach)
    (hreach : 2 ≤ C.reach) :
    ∀ x : V, T.Adj B x → x = hT.treeParent v B := by
  have hBv : B ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at hB_dist; omega
  intro x hadj
  have hxv : x ≠ v := fun h ↦ by
    have hd1 : T.dist v B = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h ▸ hadj.symm)
    omega
  have hx_mem : x ∈ C.verts := C.mem_verts_of_adj hB_mem hxv hadj
  have hx_le : T.dist v x ≤ C.reach := C.dist_le_reach_of_mem_verts hT.connected hx_mem
  rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hadj with hchild | hpar
  · exfalso
    have heq := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    omega
  · exact ((hT.treeParent_eq_iff hBv).mpr hpar).symm

private lemma thm26_case1 [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ}
    {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, k ≤ T.dist (A t) (B t))
    (hk2 : 2 ≤ k) {v : V} {Cβ Cγ : DeletedComponent T v} (hβγ : Cβ ≠ Cγ)
    (hsmall : ∀ Cδ : DeletedComponent T v, Cδ ≠ Cβ → Cδ ≠ Cγ → Cδ.reach < k)
    {Bhat : V} (hBhat_mem : Bhat ∈ Cβ.verts) {tHat tTilde : Fin n} (ht_lt : tHat < tTilde)
    (hBtHat : B tHat = v)
    (htTilde_min : ∀ t : Fin n, tHat ≤ t → t < tTilde →
      A t ∉ (hT.uniquePath Bhat (B t)).support)
    (hAtTilde : A tTilde = v)
    (hBtTilde_supp : v ∈ (hT.uniquePath Bhat (B tTilde)).support) : False := by
  have hBtTilde_ne : B tTilde ≠ v := fun h ↦ by
    have hd := hdist tTilde; rw [hAtTilde, h, SimpleGraph.dist_self] at hd; omega
  have hBtTilde_notβ : B tTilde ∉ Cβ.verts := fun hmem ↦
    Cβ.notMem_verts_self (Cβ.mem_verts_of_mem_uniquePath_support hT hBhat_mem hmem hBtTilde_supp)
  have hBtTilde_γ : B tTilde ∈ Cγ.verts := by
    let C_B : DeletedComponent T v := deletedCompOf hBtTilde_ne
    have hCB_ne_β : C_B ≠ Cβ := fun h ↦ hBtTilde_notβ (h ▸ self_mem_verts_deletedCompOf hBtTilde_ne)
    have hCB_eq_γ : C_B = Cγ := by
      by_contra hne
      have hlt := hsmall C_B hCB_ne_β hne
      have hle :=
        C_B.dist_le_reach_of_mem_verts hT.connected (self_mem_verts_deletedCompOf hBtTilde_ne)
      have hd := hdist tTilde
      rw [hAtTilde] at hd
      omega
    exact hCB_eq_γ ▸ self_mem_verts_deletedCompOf hBtTilde_ne
  obtain ⟨t', ht'1, ht'2, hBt', hBafter⟩ :=
    hB.exists_last_eq_center_before_verts_of_eq ht_lt hBtHat hBtTilde_γ
  have hAt'_ne : A t' ≠ v := fun h ↦ by
    have hd := hdist t'; rw [h, hBt', SimpleGraph.dist_self] at hd; omega
  let C_A : DeletedComponent T v := deletedCompOf hAt'_ne
  have hCA_mem : C_A = Cβ ∨ C_A = Cγ := by
    by_contra hnot
    rw [not_or] at hnot
    have hlt := hsmall C_A hnot.1 hnot.2
    have hle := C_A.dist_center_le_reach_of_mem_verts hT.connected
      (self_mem_verts_deletedCompOf hAt'_ne)
    have hd := hdist t'
    rw [hBt'] at hd
    omega
  obtain ⟨t'', ht''1, ht''2, ht''_bor, -, -⟩ := hA.exists_last_mem_verts ht'2
    (self_mem_verts_deletedCompOf hAt'_ne) (hAtTilde.symm ▸ C_A.notMem_verts_self)
  have ht''_gt : t' < t'' := by
    rcases eq_or_lt_of_le ht''1 with rfl | hlt
    · exfalso
      have hd1 : T.dist (A t') (B t') = 1 := by
        rw [hBt', SimpleGraph.dist_eq_one_iff_adj]; exact ht''_bor.2.symm
      have hd := hdist t'; omega
    · exact hlt
  have hBt''_γ : B t'' ∈ Cγ.verts := hBafter t'' ht''_gt (le_of_lt ht''2)
  have hsupp : A t'' ∈ (hT.uniquePath Bhat (B t'')).support := by
    rcases hCA_mem with hCA | hCA
    · have hbor : A t'' ∈ Cβ.border := hCA ▸ ht''_bor
      rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
      rw [hbor]
      exact Cβ.borderVertex_mem_uniquePath_support_of_notMem hT hBhat_mem
        (Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβγ).symm hBt''_γ)
    · have hbor : A t'' ∈ Cγ.border := hCA ▸ ht''_bor
      rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
      rw [hbor, mem_uniquePath_reverse_iff hT]
      exact Cγ.borderVertex_mem_uniquePath_support_of_notMem hT hBt''_γ
        (Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβγ) hBhat_mem)
  exact htTilde_min t'' (ht'1.trans (le_of_lt ht''_gt)) ht''2 hsupp

private lemma thm26_case2 [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ}
    {A B : Fin n → V} (hdist : ∀ t : Fin n, k ≤ T.dist (A t) (B t))
    {v : V} {Cβ Cγ Cδ : DeletedComponent T v} (hδβ : Cδ ≠ Cβ) (hδγ : Cδ ≠ Cγ)
    (hsmall : ∀ Cε : DeletedComponent T v, Cε ≠ Cβ → Cε ≠ Cγ → Cε.reach < k)
    {Bhat : V} (hBhat_mem : Bhat ∈ Cβ.verts) {tTilde : Fin n} (hvTilde : A tTilde ∈ Cδ.verts)
    (hsupp : A tTilde ∈ (hT.uniquePath Bhat (B tTilde)).support) : False := by
  have hBhat_notδ : Bhat ∉ Cδ.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hδβ).symm hBhat_mem
  have hBtTilde_δ : B tTilde ∈ Cδ.verts := by
    by_contra hnot
    have hbr : T.IsBridge s(v, Cδ.borderVertex hT) := Cδ.isBridge_v_borderVertex hT
    have hcomp : T.bridgeReachSet v (Cδ.borderVertex hT) = Cδ.vertsᶜ :=
      (Cδ.isBridgeCut_verts hT).compl.bridgeReachSet_eq hT.connected
    have h1 : Bhat ∈ T.bridgeReachSet v (Cδ.borderVertex hT) := hcomp.symm ▸ hBhat_notδ
    have h2 : B tTilde ∈ T.bridgeReachSet v (Cδ.borderVertex hT) := hcomp.symm ▸ hnot
    have h3 : A tTilde ∈ T.bridgeReachSet v (Cδ.borderVertex hT) :=
      hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath Bhat (B tTilde))
        h1 h2 hsupp
    rw [hcomp] at h3
    exact h3 hvTilde
  have hv_in_path : v ∈ (hT.uniquePath Bhat (B tTilde)).support := by
    rw [mem_uniquePath_reverse_iff hT]
    exact Cδ.mem_uniquePath_support_of_mem_verts_of_notMem hT hBtTilde_δ hBhat_notδ
  have hsplit := hT.uniquePath_append_of_mem_support hv_in_path
  have hvTilde_not_Bhat_v : A tTilde ∉ (hT.uniquePath Bhat v).support := fun hmem ↦ by
    have hsub := Cβ.mem_insert_verts_of_isPath_from_center (Set.mem_insert_of_mem v hBhat_mem)
      (hT.uniquePath_isPath v Bhat) ((mem_uniquePath_reverse_iff hT).mp hmem)
    rcases Set.mem_insert_iff.mp hsub with heq | hmemβ
    · exact Cδ.ne_of_mem_verts hvTilde heq
    · exact Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hδβ) hvTilde hmemβ
  have hvTilde_in_v_B : A tTilde ∈ (hT.uniquePath v (B tTilde)).support := by
    rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff] at hsupp
    exact hsupp.resolve_left hvTilde_not_Bhat_v
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hvTilde_in_v_B
  have hpos := (hT.connected v (A tTilde)).pos_dist_of_ne (Cδ.ne_of_mem_verts hvTilde).symm
  have hle := Cδ.dist_le_reach_of_mem_verts hT.connected hBtTilde_δ
  have hlt := hsmall Cδ hδβ hδγ
  have hd := hdist tTilde
  omega

private lemma thm26_case3 [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ}
    {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, k ≤ T.dist (A t) (B t))
    (hk2 : 2 ≤ k) (htri_lt : triodSize T + 1 ≤ k) {v : V} {Cβ Cγ : DeletedComponent T v}
    (hβγ : Cβ ≠ Cγ) (hkβ : k ≤ Cβ.reach) {Bhat : V} (hBhat_mem : Bhat ∈ Cβ.verts)
    {tHat tTilde tTilde' : Fin n} (ht_lt : tHat < tTilde) (ht'_ge : tHat ≤ tTilde')
    (ht'_lt : tTilde' < tTilde) (hadj_t' : (SimpleGraph.pathGraph n).Adj tTilde' tTilde)
    (hBtHat : B tHat = v)
    (htTilde_min : ∀ t : Fin n, tHat ≤ t → t < tTilde →
      A t ∉ (hT.uniquePath Bhat (B t)).support)
    (hvTilde_γ : A tTilde ∈ Cγ.verts) (hv_ne_B : A tTilde ≠ B tTilde)
    (hAt'_ne_v : A tTilde' ≠ A tTilde) (hadj_Av : T.Adj (A tTilde') (A tTilde))
    (hsupp : A tTilde ∈ (hT.uniquePath Bhat (B tTilde)).support) : False := by
  have hv_ne_B' : A tTilde ≠ B tTilde' := fun h ↦ by
    have hd1 := hA.dist_le_one_of_adj hadj_t'
    have hd := hdist tTilde'
    rw [← h] at hd
    omega
  have hv_ne_vHat : v ≠ A tTilde := (Cγ.ne_of_mem_verts hvTilde_γ).symm
  have hv_ne_Bhat : Bhat ≠ A tTilde := fun h ↦
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβγ) hBhat_mem (h ▸ hvTilde_γ)
  let C_α : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_vHat
  let C_β : DeletedComponent T (A tTilde) := deletedCompOf hAt'_ne_v
  let C_γ : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_B'.symm
  have hB_in_γ : B tTilde ∈ C_γ.verts :=
    C_γ.mem_verts_of_adjOrEq (self_mem_verts_deletedCompOf hv_ne_B'.symm) hv_ne_B.symm
      (hB hadj_t')
  have hsub_α : insert v Cβ.verts ⊆ C_α.verts := Cγ.verts_subset_of_ne hT hβγ hvTilde_γ
  have hBhat_in_α : Bhat ∈ C_α.verts := hsub_α (Set.mem_insert_of_mem v hBhat_mem)
  have hα_reach : k ≤ C_α.reach :=
    hkβ.trans (le_of_lt (Cγ.reach_lt_of_ne hT hβγ hvTilde_γ))
  have hαγ : C_α ≠ C_γ := fun heq ↦
    C_α.notMem_verts_self (C_α.mem_verts_of_mem_uniquePath_support hT hBhat_in_α
      (by rw [heq]; exact hB_in_γ) hsupp)
  have hαβ : C_α ≠ C_β := fun heq ↦ by
    have hbor : A tTilde' ∈ C_α.border :=
      ⟨by rw [heq]; exact self_mem_verts_deletedCompOf hAt'_ne_v, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hBt'_notα : B tTilde' ∉ C_α.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ).symm
        (self_mem_verts_deletedCompOf hv_ne_B'.symm)
    exact htTilde_min tTilde' ht'_ge ht'_lt
      (hbor ▸ C_α.borderVertex_mem_uniquePath_support_of_notMem hT hBhat_in_α hBt'_notα)
  have hβγ' : C_β ≠ C_γ := fun heq ↦ by
    have hbor : A tTilde' ∈ C_β.border := ⟨self_mem_verts_deletedCompOf hAt'_ne_v, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hBhat_notβ : Bhat ∉ C_β.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαβ) hBhat_in_α
    have hmem := C_β.borderVertex_mem_uniquePath_support_of_notMem hT
      (by rw [heq]; exact self_mem_verts_deletedCompOf hv_ne_B'.symm) hBhat_notβ
    rw [← hbor, mem_uniquePath_reverse_iff hT] at hmem
    exact htTilde_min tTilde' ht'_ge ht'_lt hmem
  have hBtHat_α : B tHat ∈ C_α.verts := hBtHat ▸ hsub_α (Set.mem_insert v Cβ.verts)
  have hBtTilde_notα : B tTilde ∉ C_α.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ).symm hB_in_γ
  obtain ⟨t₁, ht₁_ge, ht₁_lt, ht₁_bor, -, hB_after⟩ :=
    hB.exists_last_mem_verts ht_lt hBtHat_α hBtTilde_notα
  have hA_ne : ∀ t : Fin n, t₁ ≤ t → t < tTilde → A t ≠ A tTilde := fun t ht1 ht2 heq ↦ by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · have hd1 : T.dist (A t₁) (B t₁) = 1 := by
        rw [heq, SimpleGraph.dist_eq_one_iff_adj]; exact ht₁_bor.2
      have hd := hdist t₁; omega
    · have hBt_notα : B t ∉ C_α.verts := hB_after t hlt (le_of_lt ht2)
      exact htTilde_min t (ht₁_ge.trans (le_of_lt hlt)) ht2
        (heq ▸ C_α.mem_uniquePath_support_of_mem_verts_of_notMem hT hBhat_in_α hBt_notα)
  have ht₁_le_t' : t₁ ≤ tTilde' := by
    change t₁.1 ≤ tTilde'.1
    have : t₁.1 < tTilde.1 := ht₁_lt
    have : tTilde'.1 + 1 = tTilde.1 := by
      rcases SimpleGraph.pathGraph_adj.mp hadj_t' with h | h <;> omega
    omega
  have hAt₁_β : A t₁ ∈ C_β.verts :=
    hA.mem_verts_of_forall_ne_right (i := t₁) (j := tTilde')
      (self_mem_verts_deletedCompOf hAt'_ne_v)
      (fun s hs1 hs2 ↦ hA_ne s hs1 (lt_of_le_of_lt hs2 ht'_lt)) t₁ le_rfl ht₁_le_t'
  have hswBA : SwitchesWithComponents T B A (A tTilde) C_α C_β C_γ :=
    ⟨hαβ, hαγ, hβγ', t₁, tTilde, ht₁_lt, ht₁_bor.1, hAt₁_β, hB_in_γ, rfl, hA_ne⟩
  have hminBA := pairDistMin_le_min_reach_of_switchesWithComponents hT.connected hB hA hswBA
  have : Nonempty (Fin n) := ⟨tHat⟩
  have hk_le : k ≤ min C_β.reach C_γ.reach :=
    (SimpleGraph.le_pairDistMin_iff.mpr fun t ↦ by
      rw [SimpleGraph.dist_comm]; exact hdist t).trans hminBA
  have htri := le_triodSize_of_ne hT hαβ hαγ hβγ' hα_reach
    (hk_le.trans (min_le_left _ _)) (hk_le.trans (min_le_right _ _))
  omega

private lemma thm26_case4_sub1 [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ}
    {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, k ≤ T.dist (A t) (B t))
    (hk2 : 2 ≤ k) (htri_lt : triodSize T + 1 ≤ k) {v : V} {Cβ Cγ : DeletedComponent T v}
    (hβγ : Cβ ≠ Cγ) (hkγ : k ≤ Cγ.reach) {Bhat : V} (hBhat_dist : T.dist v Bhat = Cβ.reach)
    {tHat tTilde tTilde' : Fin n} (ht'_ge : tHat ≤ tTilde') (ht'_lt : tTilde' < tTilde)
    (hadj_t' : (SimpleGraph.pathGraph n).Adj tTilde' tTilde)
    (htTilde_min : ∀ t : Fin n, tHat ≤ t → t < tTilde →
      A t ∉ (hT.uniquePath Bhat (B t)).support)
    (hvTilde_β : A tTilde ∈ Cβ.verts) (hvTilde_ne_Bhat : A tTilde ≠ Bhat)
    (hv_ne_B : A tTilde ≠ B tTilde) (hadj_Av : T.Adj (A tTilde') (A tTilde))
    (hAt'_ne_v : A tTilde' ≠ A tTilde)
    (hsupp : A tTilde ∈ (hT.uniquePath Bhat (B tTilde)).support)
    (hAt'_path : A tTilde' ∈ (hT.uniquePath Bhat v).support) : False := by
  have hvTilde_on_path : A tTilde ∈ (hT.uniquePath Bhat v).support := by
    by_contra hv_not
    have hsplit := hT.uniquePath_append_of_mem_support hAt'_path
    have hv_not_left : A tTilde ∉ (hT.uniquePath Bhat (A tTilde')).support := fun hmem ↦
      hv_not (by rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hmem)
    have hcat : hT.uniquePath Bhat (A tTilde) = (hT.uniquePath Bhat (A tTilde')).concat hadj_Av :=
      (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath Bhat (A tTilde')).concat
        hv_not_left hadj_Av)).symm
    have hAt'_in_v : A tTilde' ∈ (hT.uniquePath Bhat (A tTilde)).support := by
      rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl (hT.uniquePath Bhat (A tTilde')).end_mem_support
    have hsplit2 := hT.uniquePath_append_of_mem_support hsupp
    have hAt'_in_B : A tTilde' ∈ (hT.uniquePath Bhat (B tTilde)).support := by
      rw [← hsplit2, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hAt'_in_v
    have hAt'_eq_Bt : A tTilde' = B tTilde :=
      mem_uniquePath_support_of_adjOrEq hT (hB hadj_t') hAt'_in_B
        (htTilde_min tTilde' ht'_ge ht'_lt)
    have hd1 : T.dist (A tTilde) (B tTilde) = 1 := by
      rw [← hAt'_eq_Bt, SimpleGraph.dist_eq_one_iff_adj]; exact hadj_Av.symm
    have hd := hdist tTilde; omega
  have hv_ne_vHat : v ≠ A tTilde := (Cβ.ne_of_mem_verts hvTilde_β).symm
  let C_α : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_vHat
  let C_β : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_B.symm
  let C_γ : DeletedComponent T (A tTilde) := deletedCompOf hvTilde_ne_Bhat.symm
  have hαγ' : C_α ≠ C_γ :=
    ((mem_uniquePath_support_iff_deletedCompOf_ne hT hv_ne_vHat hvTilde_ne_Bhat.symm).mp
      ((mem_uniquePath_reverse_iff hT).mp hvTilde_on_path))
  have hβγ' : C_β ≠ C_γ :=
    ((mem_uniquePath_support_iff_deletedCompOf_ne hT hv_ne_B.symm hvTilde_ne_Bhat.symm).mp
      ((mem_uniquePath_reverse_iff hT).mp hsupp))
  have hBt'_ne_v : B tTilde' ≠ A tTilde := fun h ↦ by
    have hd1 := hA.dist_le_one_of_adj hadj_t'
    have hd := hdist tTilde'; rw [h] at hd; omega
  have hBt'_in_β : B tTilde' ∈ C_β.verts :=
    C_β.mem_verts_of_adjOrEq (self_mem_verts_deletedCompOf hv_ne_B.symm) hBt'_ne_v
      (SimpleGraph.adjOrEq_symm (hB hadj_t'))
  have hAt'_in_α : A tTilde' ∈ C_α.verts := by
    have hsplit := hT.uniquePath_append_of_mem_support hvTilde_on_path
    rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff] at hAt'_path
    rcases hAt'_path with hL | hR
    · exfalso
      have hmem : A tTilde' ∈ insert (A tTilde) C_γ.verts :=
        C_γ.mem_insert_verts_of_isPath_from_center
          (Set.mem_insert_of_mem (A tTilde) (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm))
          (hT.uniquePath_isPath (A tTilde) Bhat) ((mem_uniquePath_reverse_iff hT).mp hL)
      have hAt'_in_γ : A tTilde' ∈ C_γ.verts := (Set.mem_insert_iff.mp hmem).resolve_left hAt'_ne_v
      have hbor : A tTilde' ∈ C_γ.border := ⟨hAt'_in_γ, hadj_Av.symm⟩
      rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
      have hBt'_notγ : B tTilde' ∉ C_γ.verts :=
        Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβγ') hBt'_in_β
      have hmem2 := C_γ.borderVertex_mem_uniquePath_support_of_notMem hT
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm) hBt'_notγ
      rw [← hbor] at hmem2
      exact htTilde_min tTilde' ht'_ge ht'_lt hmem2
    · have hmem : A tTilde' ∈ insert (A tTilde) C_α.verts :=
        C_α.mem_insert_verts_of_isPath_from_center
          (Set.mem_insert_of_mem (A tTilde) (self_mem_verts_deletedCompOf hv_ne_vHat))
          (hT.uniquePath_isPath (A tTilde) v) hR
      exact (Set.mem_insert_iff.mp hmem).resolve_left hAt'_ne_v
  have hαβ' : C_α ≠ C_β := fun heq ↦ by
    have hbor : A tTilde' ∈ C_α.border := ⟨hAt'_in_α, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hBhat_notα : Bhat ∉ C_α.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ').symm
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm)
    have hmem := C_α.borderVertex_mem_uniquePath_support_of_notMem hT
      (by rw [heq]; exact hBt'_in_β) hBhat_notα
    rw [← hbor, mem_uniquePath_reverse_iff hT] at hmem
    exact htTilde_min tTilde' ht'_ge ht'_lt hmem
  have hkα' : k ≤ C_α.reach :=
    hkγ.trans (le_of_lt (Cβ.reach_lt_of_ne hT hβγ.symm hvTilde_β))
  have hkβ' : k ≤ C_β.reach := by
    have hd := hdist tTilde
    have hle :=
      C_β.dist_le_reach_of_mem_verts hT.connected (self_mem_verts_deletedCompOf hv_ne_B.symm)
    omega
  have hβ_le_γ : C_β.reach ≤ C_γ.reach := by
    have hpar := Cβ.reach_add_dist_le_parent_reach hT hvTilde_β hαβ'.symm
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hvTilde_on_path
    have hcomm1 : T.dist Bhat v = T.dist v Bhat := SimpleGraph.dist_comm
    have hcomm2 : T.dist Bhat (A tTilde) = T.dist (A tTilde) Bhat := SimpleGraph.dist_comm
    have hle := C_γ.dist_le_reach_of_mem_verts hT.connected
      (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm)
    omega
  have hkγ' : k ≤ C_γ.reach := hkβ'.trans hβ_le_γ
  have htri := le_triodSize_of_ne hT hαβ' hαγ' hβγ' hkα' hkβ' hkγ'
  omega

private lemma thm26_case4_sub2 [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {n k : ℕ}
    {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, k ≤ T.dist (A t) (B t))
    (hk2 : 2 ≤ k) (htri_lt : triodSize T + 1 ≤ k) {v : V} {Cβ Cγ : DeletedComponent T v}
    (hβγ : Cβ ≠ Cγ) (hkγ : k ≤ Cγ.reach) {Bhat : V} (hBhat_dist : T.dist v Bhat = Cβ.reach)
    {tHat tTilde tTilde' : Fin n} (ht'_ge : tHat ≤ tTilde') (ht'_lt : tTilde' < tTilde)
    (hadj_t' : (SimpleGraph.pathGraph n).Adj tTilde' tTilde) (hAtHat_γ : A tHat ∈ Cγ.verts)
    (hBtHat : B tHat = v)
    (htTilde_min : ∀ t : Fin n, tHat ≤ t → t < tTilde →
      A t ∉ (hT.uniquePath Bhat (B t)).support)
    (hvTilde_β : A tTilde ∈ Cβ.verts) (hvTilde_ne_Bhat : A tTilde ≠ Bhat)
    (hv_ne_B : A tTilde ≠ B tTilde) (hadj_Av : T.Adj (A tTilde') (A tTilde))
    (hAt'_ne_v : A tTilde' ≠ A tTilde)
    (hsupp : A tTilde ∈ (hT.uniquePath Bhat (B tTilde)).support)
    (hAt'_not_path : A tTilde' ∉ (hT.uniquePath Bhat v).support) : False := by
  have hv_ne_B' : A tTilde ≠ B tTilde' := fun h ↦ by
    have hd1 := hA.dist_le_one_of_adj hadj_t'
    have hd := hdist tTilde'; rw [← h] at hd; omega
  have hv_ne_vHat : v ≠ A tTilde := (Cβ.ne_of_mem_verts hvTilde_β).symm
  let C_α : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_vHat
  let C_β : DeletedComponent T (A tTilde) := deletedCompOf hvTilde_ne_Bhat.symm
  let C_γ : DeletedComponent T (A tTilde) := deletedCompOf hAt'_ne_v
  let C_δ : DeletedComponent T (A tTilde) := deletedCompOf hv_ne_B'.symm
  have hBtTilde_δ : B tTilde ∈ C_δ.verts :=
    C_δ.mem_verts_of_adjOrEq (self_mem_verts_deletedCompOf hv_ne_B'.symm) hv_ne_B.symm (hB hadj_t')
  have hβδ' : C_β ≠ C_δ := fun heq ↦
    C_β.notMem_verts_self (C_β.mem_verts_of_mem_uniquePath_support hT
      (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm) (by rw [heq]; exact hBtTilde_δ) hsupp)
  have hγβ' : C_γ ≠ C_β := fun heq ↦ by
    have hbor : A tTilde' ∈ C_γ.border := ⟨self_mem_verts_deletedCompOf hAt'_ne_v, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hγδ : C_γ ≠ C_δ := by rw [heq]; exact hβδ'
    have hBt'_notγ : B tTilde' ∉ C_γ.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hγδ.symm)
        (self_mem_verts_deletedCompOf hv_ne_B'.symm)
    have hmem := C_γ.borderVertex_mem_uniquePath_support_of_notMem hT
      (by rw [heq]; exact self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm) hBt'_notγ
    rw [← hbor] at hmem; exact htTilde_min tTilde' ht'_ge ht'_lt hmem
  have hγδ' : C_γ ≠ C_δ := fun heq ↦ by
    have hbor : A tTilde' ∈ C_γ.border := ⟨self_mem_verts_deletedCompOf hAt'_ne_v, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hBhat_notγ : Bhat ∉ C_γ.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hγβ'.symm)
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm)
    have hmem := C_γ.borderVertex_mem_uniquePath_support_of_notMem hT
      (by rw [heq]; exact self_mem_verts_deletedCompOf hv_ne_B'.symm) hBhat_notγ
    rw [← hbor, mem_uniquePath_reverse_iff hT] at hmem
    exact htTilde_min tTilde' ht'_ge ht'_lt hmem
  have hαγ' : C_α ≠ C_γ := fun heq ↦ by
    have hbor : A tTilde' ∈ C_α.border :=
      ⟨by rw [heq]; exact self_mem_verts_deletedCompOf hAt'_ne_v, hadj_Av.symm⟩
    rw [DeletedComponent.border_eq_singleton hT, Set.mem_singleton_iff] at hbor
    have hαβ : C_α ≠ C_β := by rw [heq]; exact hγβ'
    have hBhat_notα : Bhat ∉ C_α.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαβ.symm)
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm)
    have hmem := C_α.borderVertex_mem_uniquePath_support_of_notMem hT
      (self_mem_verts_deletedCompOf hv_ne_vHat) hBhat_notα
    rw [← hbor, mem_uniquePath_reverse_iff hT] at hmem; exact hAt'_not_path hmem
  have hkα' : k ≤ C_α.reach :=
    hkγ.trans (le_of_lt (Cβ.reach_lt_of_ne hT hβγ.symm hvTilde_β))
  have hle_β' : ∀ C'' : DeletedComponent T (A tTilde), C'' ≠ C_α → C''.reach ≤ C_β.reach := by
    intro C'' hC''
    have hpar := Cβ.reach_add_dist_le_parent_reach hT hvTilde_β hC''
    have htri := hT.connected.dist_triangle (u := Bhat) (v := A tTilde) (w := v)
    have hcomm1 : T.dist Bhat v = T.dist v Bhat := SimpleGraph.dist_comm
    have hcomm2 : T.dist Bhat (A tTilde) = T.dist (A tTilde) Bhat := SimpleGraph.dist_comm
    have hle := C_β.dist_le_reach_of_mem_verts hT.connected
      (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm)
    omega
  by_cases hαδ' : C_α = C_δ
  · have hαβ' : C_α ≠ C_β := hαδ' ▸ hβδ'.symm
    have hsub_α : insert v Cγ.verts ⊆ C_α.verts := Cβ.verts_subset_of_ne hT hβγ.symm hvTilde_β
    have hAtHat_α : A tHat ∈ C_α.verts := hsub_α (Set.mem_insert_of_mem v hAtHat_γ)
    have hAtHat_not_cl : A tHat ∉ insert (A tTilde) C_γ.verts := by
      rintro (heq | hmem)
      · rw [heq] at hAtHat_α; exact C_α.notMem_verts_self hAtHat_α
      · exact Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ') hAtHat_α hmem
    classical
    let S : Finset (Fin n) :=
      Finset.univ.filter fun t ↦ tHat ≤ t ∧ t ≤ tTilde' ∧ A t ∉ insert (A tTilde) C_γ.verts
    have hS : S.Nonempty := ⟨tHat, Finset.mem_filter.mpr
      ⟨Finset.mem_univ tHat, le_rfl, ht'_ge, hAtHat_not_cl⟩⟩
    let t' : Fin n := S.max' hS
    have ht'_mem := Finset.mem_filter.mp (S.max'_mem hS)
    have ht'_1 : tHat ≤ t' := ht'_mem.2.1
    have ht'_2 : t' ≤ tTilde' := ht'_mem.2.2.1
    have ht'_not : A t' ∉ insert (A tTilde) C_γ.verts := ht'_mem.2.2.2
    have ht'_lt' : t' < tTilde' := lt_of_le_of_ne ht'_2 fun heq ↦
      ht'_not (heq ▸ Set.mem_insert_of_mem (A tTilde) (self_mem_verts_deletedCompOf hAt'_ne_v))
    let t₁ : Fin n := ⟨t'.1 + 1, by omega⟩
    have ht't₁ : t' < t₁ := by change t'.1 < t'.1 + 1; omega
    have ht₁_le : t₁ ≤ tTilde' := by
      change t'.1 + 1 ≤ tTilde'.1; have : t'.1 < tTilde'.1 := ht'_lt'; omega
    have hA_after : ∀ s : Fin n, t' < s → s ≤ tTilde' → A s ∈ insert (A tTilde) C_γ.verts := by
      intro s hs1 hs2; by_contra hnot
      exact not_le_of_gt hs1 (Finset.le_max' S s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ht'_1.trans (le_of_lt hs1), hs2, hnot⟩))
    have hAt₁_cl : A t₁ ∈ insert (A tTilde) C_γ.verts := hA_after t₁ ht't₁ ht₁_le
    have hadj_t't₁ : (SimpleGraph.pathGraph n).Adj t' t₁ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have hAt₁_eq : A t₁ = A tTilde := by
      by_contra hne
      have hAt₁_γ : A t₁ ∈ C_γ.verts := (Set.mem_insert_iff.mp hAt₁_cl).resolve_left hne
      have hAt'_notγ : A t' ∉ C_γ.verts := fun h ↦ ht'_not (Set.mem_insert_of_mem (A tTilde) h)
      have heq := C_γ.eq_center_and_mem_border_of_adjOrEq_of_notMem hAt₁_γ hAt'_notγ
        (SimpleGraph.adjOrEq_symm (hA hadj_t't₁))
      exact ht'_not (by rw [heq.1]; exact Set.mem_insert (A tTilde) C_γ.verts)
    have hBt₁_in_β : B t₁ ∈ C_β.verts := by
      by_contra hnot
      have hmem := C_β.mem_uniquePath_support_of_mem_verts_of_notMem hT
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm) hnot
      exact htTilde_min t₁ (ht'_1.trans (le_of_lt ht't₁)) (lt_of_le_of_lt ht₁_le ht'_lt)
        (hAt₁_eq ▸ hmem)
    have ht₁_lt_t' : t₁ < tTilde' := lt_of_le_of_ne ht₁_le fun heq ↦
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβδ') hBt₁_in_β
        (heq ▸ self_mem_verts_deletedCompOf hv_ne_B'.symm)
    obtain ⟨t'', ht''1, ht''2, hBt''⟩ := hB.exists_eq_of_mem_verts_ne ht₁_lt_t' hBt₁_in_β
      (by rw [hαδ']; exact self_mem_verts_deletedCompOf hv_ne_B'.symm) hαβ'.symm
    have hAt''_ne : A t'' ≠ A tTilde := fun h ↦ by
      have hd := hdist t''; rw [h, hBt'', SimpleGraph.dist_self] at hd; omega
    have hAt''_γ : A t'' ∈ C_γ.verts :=
      (Set.mem_insert_iff.mp (hA_after t'' (ht't₁.trans ht''1) (le_of_lt ht''2))).resolve_left
        hAt''_ne
    have hkγ' : k ≤ C_γ.reach := by
      have hd := hdist t''
      have hle := C_γ.dist_center_le_reach_of_mem_verts hT.connected hAt''_γ
      rw [hBt''] at hd; omega
    have hkβ' : k ≤ C_β.reach := hkγ'.trans (hle_β' C_γ hαγ'.symm)
    have htri := le_triodSize_of_ne hT hαβ' hαγ' hγβ'.symm hkα' hkβ' hkγ'
    omega
  · have hBtHat_notδ : B tHat ∉ C_δ.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαδ')
        (hBtHat ▸ self_mem_verts_deletedCompOf hv_ne_vHat)
    have htHat_lt_t' : tHat < tTilde' := lt_of_le_of_ne ht'_ge fun heq ↦
      hBtHat_notδ (heq ▸ self_mem_verts_deletedCompOf hv_ne_B'.symm)
    obtain ⟨t', ht'1, ht'2, hBt', hBafter⟩ :=
      hB.exists_last_eq_center_before_verts htHat_lt_t' hBtHat_notδ
        (self_mem_verts_deletedCompOf hv_ne_B'.symm)
    have hAt'_ne : A t' ≠ A tTilde := fun h ↦ by
      have hd := hdist t'; rw [h, hBt', SimpleGraph.dist_self] at hd; omega
    have hAt'_γ : A t' ∈ C_γ.verts := by
      by_contra hnot
      obtain ⟨t'', ht''1, ht''2, hAt'', -⟩ :=
        hA.exists_last_eq_center_before_verts ht'2 hnot (self_mem_verts_deletedCompOf hAt'_ne_v)
      have ht''_gt : t' < t'' := lt_of_le_of_ne ht''1 fun heq ↦ hAt'_ne (heq ▸ hAt'')
      have hBt''_δ : B t'' ∈ C_δ.verts := hBafter t'' ht''_gt (le_of_lt ht''2)
      have hBt''_notβ : B t'' ∉ C_β.verts :=
        Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβδ'.symm) hBt''_δ
      have hmem := C_β.mem_uniquePath_support_of_mem_verts_of_notMem hT
        (self_mem_verts_deletedCompOf hvTilde_ne_Bhat.symm) hBt''_notβ
      exact htTilde_min t'' (ht'1.trans (le_of_lt ht''_gt)) (ht''2.trans ht'_lt) (hAt'' ▸ hmem)
    have hkγ' : k ≤ C_γ.reach := by
      have hd := hdist t'
      have hle := C_γ.dist_center_le_reach_of_mem_verts hT.connected hAt'_γ
      rw [hBt'] at hd; omega
    have hkδ' : k ≤ C_δ.reach := by
      have hd := hdist tTilde
      have hle := C_δ.dist_le_reach_of_mem_verts hT.connected hBtTilde_δ
      omega
    have htri := le_triodSize_of_ne hT hαγ' hαδ' hγδ' hkα' hkγ' hkδ'
    omega

/-- Upper bound for the strong vertex span of a finite tree: if `2 ≤ T.strongVertexSpan`, then
`T.strongVertexSpan ≤ triodSize T`. -/
theorem strongVertexSpan_le_triodSize [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hspan : 2 ≤ T.strongVertexSpan) : T.strongVertexSpan ≤ triodSize T := by
  by_contra hnot
  let k : ℕ := T.strongVertexSpan
  have hk_tri : triodSize T + 1 ≤ k := Nat.lt_of_not_ge hnot
  obtain ⟨m, m₁, A, B, a₀, u₀, hm₁, hau₀, ha_uniq, hA, hB, hdist, hA0, hBhit, hAhit⟩ :=
    exists_leaf_anchored_walks hT hspan rfl
  classical
  let n : ℕ := m + 1
  have hm₁_lt : m₁ < n := Nat.lt_succ_of_le hm₁
  let S₁ : Finset (Fin n) := Finset.univ.filter fun t ↦ t.1 ≤ m₁ ∧ B t = a₀
  have hS₁ : S₁.Nonempty := by
    obtain ⟨t, ht, hBt⟩ := hBhit a₀
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, hBt⟩⟩
  let s : Fin n := S₁.min' hS₁
  have hs_mem := Finset.mem_filter.mp (S₁.min'_mem hS₁)
  have hs_le' : s.1 ≤ m₁ := hs_mem.2.1
  have hBs : B s = a₀ := hs_mem.2.2
  have hB_lt_s : ∀ t : Fin n, t < s → B t ≠ a₀ := fun t hts hBt ↦
    not_lt_of_ge (Finset.min'_le S₁ t (Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, le_trans (le_of_lt hts) hs_le', hBt⟩)) hts
  have hs_pos : ⟨0, Nat.zero_lt_succ m⟩ < s := by
    refine Fin.pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hd := hdist ⟨0, Nat.zero_lt_succ m⟩
    rw [hA0, ← hBs, show ⟨0, Nat.zero_lt_succ m⟩ = s from h0.symm, SimpleGraph.dist_self] at hd
    omega
  let s' : Fin n := ⟨s.1 - 1, by omega⟩
  have hs'_lt : s' < s := by change s.1 - 1 < s.1; have : 0 < s.1 := hs_pos; omega
  have hadj_s' : (SimpleGraph.pathGraph n).Adj s' s :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [s']; omega))
  have hBs'_ne : B s' ≠ a₀ := hB_lt_s s' hs'_lt
  have hBs'_adj : T.Adj a₀ (B s') :=
    ((SimpleGraph.adjOrEq_iff.mp (hB.isWeakHom hadj_s')).resolve_right (hBs ▸ hBs'_ne) |>
      fun h ↦ hBs ▸ h.symm)
  have hBs'_eq : B s' = u₀ := ha_uniq (B s') hBs'_adj
  have hAs'_ne : A s' ≠ a₀ := fun h ↦ by
    have hd1 : T.dist a₀ (B s') = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hBs'_adj
    have hd := hdist s'; rw [h, hd1] at hd; omega
  have hs'_in : B s' ∈ (hT.uniquePath (A ⟨0, Nat.zero_lt_succ m⟩) (A s')).support := by
    rw [hA0, hBs'_eq]; exact mem_uniquePath_support_of_unique_adj hT ha_uniq hAs'_ne
  let S₂ : Finset (Fin n) := Finset.univ.filter fun t ↦
    t < s ∧ B t ∈ (hT.uniquePath (A ⟨0, Nat.zero_lt_succ m⟩) (A t)).support
  have hS₂ : S₂.Nonempty := ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'_lt, hs'_in⟩⟩
  let tHat : Fin n := S₂.min' hS₂
  have htHat_mem := Finset.mem_filter.mp (S₂.min'_mem hS₂)
  have htHat_lt_s' : tHat < s := htHat_mem.2.1
  have htHat_supp : B tHat ∈ (hT.uniquePath (A ⟨0, Nat.zero_lt_succ m⟩) (A tHat)).support :=
    htHat_mem.2.2
  have htHat_pos : ⟨0, Nat.zero_lt_succ m⟩ < tHat := by
    refine Fin.pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hsup := htHat_supp
    rw [show ⟨0, Nat.zero_lt_succ m⟩ = tHat from h0.symm, hT.uniquePath_self,
      SimpleGraph.Walk.support_nil, List.mem_singleton] at hsup
    have hd := hdist ⟨0, Nat.zero_lt_succ m⟩
    rw [show ⟨0, Nat.zero_lt_succ m⟩ = tHat from h0.symm, ← hsup, SimpleGraph.dist_self] at hd
    omega
  have htHat_ne : B tHat ≠ A ⟨0, Nat.zero_lt_succ m⟩ :=
    hA0.symm ▸ hB_lt_s tHat htHat_lt_s'
  have htHat_h1 : ∀ t : Fin n, ⟨0, Nat.zero_lt_succ m⟩ ≤ t → t < tHat →
      B t ∉ (hT.uniquePath (A ⟨0, Nat.zero_lt_succ m⟩) (A t)).support := fun t _ htt hmem ↦
    not_lt_of_ge (Finset.min'_le S₂ t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htt.trans htHat_lt_s', hmem⟩)) htt
  obtain ⟨hAtHat_ne, Cβ, t₀, -, -, -, -, -, hAtHat_γ, -, hsw⟩ :=
    exists_switchesWithComponents_of_path_crossing hT hA.isWeakHom hB.isWeakHom
      (fun t ↦ hspan.trans (hdist t)) htHat_pos htHat_ne htHat_h1 htHat_supp
  let vHat : V := B tHat
  let Cα : DeletedComponent T vHat := deletedCompOf htHat_ne.symm
  let Cγ : DeletedComponent T vHat := deletedCompOf hAtHat_ne
  obtain ⟨hαβ, hαγ, hβγ, -⟩ := switchesWithComponents_iff.mp hsw
  have hmin_le := pairDistMin_le_min_reach_of_switchesWithComponents hT.connected
    hA.isWeakHom hB.isWeakHom hsw
  have hk_min : k ≤ T.pairDistMin A B := SimpleGraph.le_pairDistMin_iff.mpr hdist
  have hkβ : k ≤ Cβ.reach := (hk_min.trans hmin_le).trans (min_le_left _ _)
  have hkγ : k ≤ Cγ.reach := (hk_min.trans hmin_le).trans (min_le_right _ _)
  have hsmall : ∀ Cδ : DeletedComponent T vHat, Cδ ≠ Cβ → Cδ ≠ Cγ → Cδ.reach < k := by
    intro Cδ hδβ hδγ; by_contra hge
    have htri := le_triodSize_of_ne hT hβγ hδβ.symm hδγ.symm hkβ hkγ (Nat.le_of_not_lt hge)
    omega
  obtain ⟨Bhat, hBhat_mem, hBhat_dist⟩ := Cβ.exists_mem_verts_dist_eq_reach hT.connected
  have hBhat_uniq := attaining_reach_is_terminal hT hBhat_mem hBhat_dist (hspan.trans hkβ)
  let S₃ : Finset (Fin n) :=
    Finset.univ.filter fun t ↦ tHat ≤ t ∧ A t ∈ (hT.uniquePath Bhat (B t)).support
  have hS₃ : S₃.Nonempty := by
    obtain ⟨t, ht_ge, hAt⟩ := hAhit Bhat
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_, ?_⟩⟩
    · change tHat.1 ≤ t.1; have : tHat.1 < s.1 := htHat_lt_s'; omega
    · rw [hAt]; exact (hT.uniquePath Bhat (B t)).start_mem_support
  let tTilde : Fin n := S₃.min' hS₃
  have htTilde_mem := Finset.mem_filter.mp (S₃.min'_mem hS₃)
  have ht_le : tHat ≤ tTilde := htTilde_mem.2.1
  have hAtTilde_supp : A tTilde ∈ (hT.uniquePath Bhat (B tTilde)).support := htTilde_mem.2.2
  have htTilde_min : ∀ t : Fin n, tHat ≤ t → t < tTilde →
      A t ∉ (hT.uniquePath Bhat (B t)).support := fun t h1 h2 hmem ↦
    not_lt_of_ge (Finset.min'_le S₃ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, hmem⟩)) h2
  have ht_lt : tHat < tTilde := by
    refine lt_of_le_of_ne ht_le fun heq ↦ ?_
    have hsup := hAtTilde_supp; rw [← heq] at hsup
    have hsub := Cβ.mem_insert_verts_of_isPath_from_center (Set.mem_insert_of_mem vHat hBhat_mem)
      (hT.uniquePath_isPath vHat Bhat) ((mem_uniquePath_reverse_iff hT).mp hsup)
    rcases Set.mem_insert_iff.mp hsub with heq2 | hmemβ
    · exact hAtHat_ne heq2
    · exact Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hβγ) hmemβ hAtHat_γ
  let tTilde' : Fin n := ⟨tTilde.1 - 1, by omega⟩
  have ht'_ge : tHat ≤ tTilde' := by
    change tHat.1 ≤ tTilde.1 - 1; have : tHat.1 < tTilde.1 := ht_lt; omega
  have ht'_lt : tTilde' < tTilde := by
    change tTilde.1 - 1 < tTilde.1; have : tHat.1 < tTilde.1 := ht_lt; omega
  have hadj_t' : (SimpleGraph.pathGraph n).Adj tTilde' tTilde :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [tTilde']; omega))
  have hv_ne_B : A tTilde ≠ B tTilde := fun h ↦ by
    have hd := hdist tTilde; rw [h, SimpleGraph.dist_self] at hd; omega
  have hAt'_ne_v : A tTilde' ≠ A tTilde := fun h ↦ by
    have hnot := htTilde_min tTilde' ht'_ge ht'_lt
    exact hv_ne_B (mem_uniquePath_support_of_adjOrEq hT (hB.isWeakHom hadj_t')
      hAtTilde_supp (h ▸ hnot))
  have hadj_Av : T.Adj (A tTilde') (A tTilde) :=
    (SimpleGraph.adjOrEq_iff.mp (hA.isWeakHom hadj_t')).resolve_right hAt'_ne_v
  have hvTilde_ne_Bhat : A tTilde ≠ Bhat := by
    intro heq
    have hAt'_eq : A tTilde' = hT.treeParent vHat Bhat :=
      hBhat_uniq (A tTilde') (heq ▸ hadj_Av.symm)
    have hBt'_ne_Bhat : B tTilde' ≠ Bhat := fun h ↦ by
      have hd1 : T.dist (A tTilde') Bhat = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (heq ▸ hadj_Av)
      have hd := hdist tTilde'; rw [h, hd1] at hd; omega
    have hAt'_supp : A tTilde' ∈ (hT.uniquePath Bhat (B tTilde')).support := by
      rw [hAt'_eq]; exact mem_uniquePath_support_of_unique_adj hT hBhat_uniq hBt'_ne_Bhat
    exact htTilde_min tTilde' ht'_ge ht'_lt hAt'_supp
  by_cases hv_eq : A tTilde = vHat
  · have hv_eq' : A tTilde = B tHat := hv_eq
    exact thm26_case1 hT hA.isWeakHom hB.isWeakHom hdist hspan hβγ hsmall hBhat_mem ht_lt rfl
      htTilde_min hv_eq' (by rw [← hv_eq']; exact hAtTilde_supp)
  · let Cδ : DeletedComponent T vHat := deletedCompOf hv_eq
    have hv_in_δ : A tTilde ∈ Cδ.verts := self_mem_verts_deletedCompOf hv_eq
    by_cases hδβ : Cδ = Cβ
    · have hv_in_β : A tTilde ∈ Cβ.verts := DeletedComponent.mem_verts_iff.mpr ⟨hv_eq, hδβ⟩
      by_cases hpath : A tTilde' ∈ (hT.uniquePath Bhat vHat).support
      · exact thm26_case4_sub1 hT hA.isWeakHom hB.isWeakHom hdist hspan hk_tri hβγ hkγ
          hBhat_dist ht'_ge ht'_lt hadj_t' htTilde_min hv_in_β hvTilde_ne_Bhat hv_ne_B
          hadj_Av hAt'_ne_v hAtTilde_supp hpath
      · exact thm26_case4_sub2 hT hA.isWeakHom hB.isWeakHom hdist hspan hk_tri hβγ hkγ
          hBhat_dist ht'_ge ht'_lt hadj_t' hAtHat_γ rfl htTilde_min hv_in_β hvTilde_ne_Bhat
          hv_ne_B hadj_Av hAt'_ne_v hAtTilde_supp hpath
    · by_cases hδγ : Cδ = Cγ
      · have hv_in_γ : A tTilde ∈ Cγ.verts := DeletedComponent.mem_verts_iff.mpr ⟨hv_eq, hδγ⟩
        exact thm26_case3 hT hA.isWeakHom hB.isWeakHom hdist hspan hk_tri hβγ hkβ hBhat_mem ht_lt
          ht'_ge ht'_lt hadj_t' rfl htTilde_min hv_in_γ hv_ne_B hAt'_ne_v hadj_Av hAtTilde_supp
      · exact thm26_case2 hT hdist hδβ hδγ hsmall hBhat_mem hv_in_δ hAtTilde_supp

end UpperBound

/-! ### 2. Lower Bound and Exact Strong Vertex Span of Trees -/

section LowerBoundAndFormula

variable {V : Type*}

private def triodSubgraph (T : SimpleGraph V) (v₁ v₂ v₃ : V) {v : V}
    (C₁ C₂ C₃ : DeletedComponent T v) : (T ⊠ T).Subgraph :=
  (⊤ : (T ⊠ T).Subgraph).induce
    (({v₁} ×ˢ C₁.vertsᶜ) ∪ (C₂.vertsᶜ ×ˢ {v₂}) ∪ ({v₃} ×ˢ C₃.vertsᶜ) ∪ (C₁.vertsᶜ ×ˢ {v₁}))

private lemma triodSubgraph_adj {T : SimpleGraph V} {v₁ v₂ v₃ v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} {p q : V × V} :
    (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).Adj p q ↔
      (T ⊠ T).Adj p q ∧ p ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts ∧
        q ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts := by
  simp only [triodSubgraph, SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj,
    SimpleGraph.Subgraph.induce_verts]
  tauto

private lemma triodSubgraph_mem_iff {T : SimpleGraph V} {v₁ v₂ v₃ v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} {p : V × V} :
    p ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts ↔
      (p.1 = v₁ ∧ p.2 ∉ C₁.verts) ∨ (p.1 ∉ C₂.verts ∧ p.2 = v₂) ∨
        (p.1 = v₃ ∧ p.2 ∉ C₃.verts) ∨ (p.1 ∉ C₁.verts ∧ p.2 = v₁) := by
  simp only [triodSubgraph, SimpleGraph.Subgraph.induce_verts, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_compl_iff]
  tauto

private lemma connected_induce_compl_verts {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    (C : DeletedComponent T v) : (T.induce C.vertsᶜ).Connected := by
  have hcomp : T.bridgeReachSet v (C.borderVertex hT) = C.vertsᶜ :=
    (C.isBridgeCut_verts hT).compl.bridgeReachSet_eq hT.connected
  rw [← hcomp]
  exact SimpleGraph.connected_induce_bridgeReachSet T v (C.borderVertex hT)

private lemma triodSubgraph_reachable_fix_fst {T : SimpleGraph V} {v₁ v₂ v₃ v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} {a : V} {C : DeletedComponent T v}
    (hsub : ∀ x ∉ C.verts, (a, x) ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts)
    {x y : V} (hx : x ∉ C.verts) (hy : y ∉ C.verts)
    (hreach : (T.induce C.vertsᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).coe.Reachable ⟨(a, x), hsub x hx⟩
      ⟨(a, y), hsub y hy⟩ := by
  let H := triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃
  let φ : T.induce C.vertsᶜ →g H.coe :=
    { toFun := fun z ↦ ⟨(a, z.1), hsub z.1 z.2⟩
      map_rel' := by
        intro z₁ z₂ hadj
        exact triodSubgraph_adj.mpr ⟨SimpleGraph.boxProd_le_strongProd T T
          (SimpleGraph.boxProd_adj_right.mpr hadj), hsub z₁.1 z₁.2, hsub z₂.1 z₂.2⟩ }
  exact hreach.map φ

private lemma triodSubgraph_reachable_fix_snd {T : SimpleGraph V} {v₁ v₂ v₃ v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} {b : V} {C : DeletedComponent T v}
    (hsub : ∀ x ∉ C.verts, (x, b) ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts)
    {x y : V} (hx : x ∉ C.verts) (hy : y ∉ C.verts)
    (hreach : (T.induce C.vertsᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).coe.Reachable ⟨(x, b), hsub x hx⟩
      ⟨(y, b), hsub y hy⟩ := by
  let H := triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃
  let φ : T.induce C.vertsᶜ →g H.coe :=
    { toFun := fun z ↦ ⟨(z.1, b), hsub z.1 z.2⟩
      map_rel' := by
        intro z₁ z₂ hadj
        exact triodSubgraph_adj.mpr ⟨SimpleGraph.boxProd_le_strongProd T T
          (SimpleGraph.boxProd_adj_left.mpr hadj), hsub z₁.1 z₁.2, hsub z₂.1 z₂.2⟩ }
  exact hreach.map φ

private lemma triodSubgraph_connected {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    {v₁ v₂ v₃ : V} (hv₁ : v₁ ∈ C₁.verts) (hv₂ : v₂ ∈ C₂.verts) (hv₃ : v₃ ∈ C₃.verts) :
    (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).Connected := by
  let H := triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃
  have h1c := connected_induce_compl_verts hT C₁
  have h2c := connected_induce_compl_verts hT C₂
  have h3c := connected_induce_compl_verts hT C₃
  have hv₁_not2 : v₁ ∉ C₂.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h12) hv₁
  have hv₁_not3 : v₁ ∉ C₃.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h13) hv₁
  have hv₂_not1 : v₂ ∉ C₁.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h12.symm) hv₂
  have hv₂_not3 : v₂ ∉ C₃.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h23) hv₂
  have hv₃_not1 : v₃ ∉ C₁.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h13.symm) hv₃
  have hv₃_not2 : v₃ ∉ C₂.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne h23.symm) hv₃
  have hP1 : ∀ x ∉ C₁.verts, (v₁, x) ∈ H.verts := fun x hx ↦
    triodSubgraph_mem_iff.mpr (Or.inl ⟨rfl, hx⟩)
  have hP2 : ∀ x ∉ C₂.verts, (x, v₂) ∈ H.verts := fun x hx ↦
    triodSubgraph_mem_iff.mpr (Or.inr (Or.inl ⟨hx, rfl⟩))
  have hP3 : ∀ x ∉ C₃.verts, (v₃, x) ∈ H.verts := fun x hx ↦
    triodSubgraph_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))
  have hP4 : ∀ x ∉ C₁.verts, (x, v₁) ∈ H.verts := fun x hx ↦
    triodSubgraph_mem_iff.mpr (Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩)))
  let base : H.verts := ⟨(v₁, v₂), hP1 v₂ hv₂_not1⟩
  have hbase_32 : H.coe.Reachable base ⟨(v₃, v₂), hP2 v₃ hv₃_not2⟩ :=
    triodSubgraph_reachable_fix_snd hP2 hv₁_not2 hv₃_not2 (h2c ⟨v₁, hv₁_not2⟩ ⟨v₃, hv₃_not2⟩)
  have hbase_31 : H.coe.Reachable base ⟨(v₃, v₁), hP3 v₁ hv₁_not3⟩ :=
    hbase_32.trans (triodSubgraph_reachable_fix_fst hP3 hv₂_not3 hv₁_not3
      (h3c ⟨v₂, hv₂_not3⟩ ⟨v₁, hv₁_not3⟩))
  have hall : ∀ p : H.verts, H.coe.Reachable base p := by
    rintro ⟨⟨a, b⟩, hp⟩
    rcases triodSubgraph_mem_iff.mp hp with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · exact triodSubgraph_reachable_fix_fst hP1 hv₂_not1 hb (h1c ⟨v₂, hv₂_not1⟩ ⟨b, hb⟩)
    · exact triodSubgraph_reachable_fix_snd hP2 hv₁_not2 ha (h2c ⟨v₁, hv₁_not2⟩ ⟨a, ha⟩)
    · exact hbase_32.trans (triodSubgraph_reachable_fix_fst hP3 hv₂_not3 hb
        (h3c ⟨v₂, hv₂_not3⟩ ⟨b, hb⟩))
    · exact hbase_31.trans (triodSubgraph_reachable_fix_snd hP4 hv₃_not1 ha
        (h1c ⟨v₃, hv₃_not1⟩ ⟨a, ha⟩))
  have : Nonempty H.verts := ⟨base⟩
  refine ⟨⟨fun p q ↦ (hall p).symm.trans (hall q)⟩⟩

private lemma triodSubgraph_spansBothFactors {T : SimpleGraph V} {v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃)
    {v₁ v₂ v₃ : V} : (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).SpansBothFactors := by
  rw [SimpleGraph.Subgraph.spansBothFactors_iff]
  intro x
  refine ⟨?_, ?_⟩
  · by_cases hx : x ∈ C₁.verts
    · exact ⟨v₂, triodSubgraph_mem_iff.mpr (Or.inr (Or.inl ⟨Set.disjoint_left.mp
        (DeletedComponent.disjoint_verts_of_ne h12) hx, rfl⟩))⟩
    · exact ⟨v₁, triodSubgraph_mem_iff.mpr (Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩)))⟩
  · by_cases hx : x ∈ C₁.verts
    · exact ⟨v₃, triodSubgraph_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Set.disjoint_left.mp
        (DeletedComponent.disjoint_verts_of_ne h13) hx⟩)))⟩
    · exact ⟨v₁, triodSubgraph_mem_iff.mpr (Or.inl ⟨rfl, hx⟩)⟩

private lemma triodSubgraph_le_dist {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} {v₁ v₂ v₃ : V} (hv₁ : v₁ ∈ C₁.verts)
    (hv₂ : v₂ ∈ C₂.verts) (hv₃ : v₃ ∈ C₃.verts) {η : ℕ}
    (hd₁ : η ≤ T.dist v v₁) (hd₂ : η ≤ T.dist v v₂) (hd₃ : η ≤ T.dist v v₃)
    {p : V × V} (hp : p ∈ (triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃).verts) : η ≤ T.dist p.1 p.2 := by
  rcases triodSubgraph_mem_iff.mp hp with ⟨hp1, h⟩ | ⟨h, hp2⟩ | ⟨hp1, h⟩ | ⟨h, hp2⟩
  · have hadd := C₁.dist_eq_add_of_mem_verts_of_notMem hT hv₁ h
    rw [SimpleGraph.dist_comm (u := v₁) (v := v)] at hadd; rw [hp1]; omega
  · have hadd := C₂.dist_eq_add_of_mem_verts_of_notMem hT hv₂ h
    rw [SimpleGraph.dist_comm (u := v₂) (v := v)] at hadd
    rw [hp2, SimpleGraph.dist_comm (u := p.1) (v := v₂)]; omega
  · have hadd := C₃.dist_eq_add_of_mem_verts_of_notMem hT hv₃ h
    rw [SimpleGraph.dist_comm (u := v₃) (v := v)] at hadd; rw [hp1]; omega
  · have hadd := C₁.dist_eq_add_of_mem_verts_of_notMem hT hv₁ h
    rw [SimpleGraph.dist_comm (u := v₁) (v := v)] at hadd
    rw [hp2, SimpleGraph.dist_comm (u := p.1) (v := v₁)]; omega

/-- Lower bound for the strong vertex span of a finite tree: `triodSize T ≤ T.strongVertexSpan`. -/
theorem triodSize_le_strongVertexSpan [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    triodSize T ≤ T.strongVertexSpan := by
  rcases Nat.eq_zero_or_pos (triodSize T) with h0 | hpos
  · omega
  · have : Nonempty V := hT.connected.nonempty
    obtain ⟨v, hv⟩ := exists_triodSizeVertex_eq_triodSize T
    have htri : triodSize T ≤ triodSizeVertex T v := hv.ge
    rw [le_triodSizeVertex_iff_exists_three hT] at htri
    rcases htri with h0 | ⟨C₁, C₂, C₃, h12, h13, h23, hr1, hr2, hr3⟩
    · omega
    · obtain ⟨v₁, hv₁, hd₁⟩ := C₁.exists_mem_verts_dist_eq_reach hT.connected
      obtain ⟨v₂, hv₂, hd₂⟩ := C₂.exists_mem_verts_dist_eq_reach hT.connected
      obtain ⟨v₃, hv₃, hd₃⟩ := C₃.exists_mem_verts_dist_eq_reach hT.connected
      let H := triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃
      have hH_conn := triodSubgraph_connected hT h12 h13 h23 hv₁ hv₂ hv₃
      have hH_span := triodSubgraph_spansBothFactors (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) h12 h13
      have hmin : triodSize T ≤ H.projDistMin T :=
        (SimpleGraph.Subgraph.le_projDistMin_iff hH_conn.nonempty).mpr fun p hp ↦
          triodSubgraph_le_dist hT hv₁ hv₂ hv₃ (hd₁ ▸ hr1) (hd₂ ▸ hr2) (hd₃ ▸ hr3) hp
      exact hmin.trans (SimpleGraph.le_traversalVertexSpan_of_subgraph hT.connected hH_conn hH_span)

/-- The strong vertex span of a graph on a subsingleton vertex type is `0`. -/
theorem strongVertexSpan_eq_zero_of_subsingleton [Subsingleton V] (T : SimpleGraph V) :
    T.strongVertexSpan = 0 :=
  SimpleGraph.strongVertexSpan_eq_zero_of_subsingleton T

/-- Every nontrivial path graph has strong vertex span `1`. -/
theorem strongVertexSpan_eq_one_of_isPathGraph [Nontrivial V] {T : SimpleGraph V}
    (hP : IsPathGraph T) : T.strongVertexSpan = 1 := by
  obtain ⟨n, -, ⟨e⟩⟩ := isPathGraph_iff.mp hP
  have hn : 2 ≤ n := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have : Nontrivial (Fin n) := ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩
    exact Fin.nontrivial_iff_two_le.mp this
  rw [e.strongVertexSpan_eq, SimpleGraph.strongVertexSpan_pathGraph hn]

/-- Every finite tree that is not a path graph has strong vertex span equal to its triod size. -/
theorem strongVertexSpan_eq_triodSize_of_not_isPathGraph [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) : T.strongVertexSpan = triodSize T := by
  have h1 : 1 ≤ triodSize T := one_le_triodSize_of_not_isPathGraph hT hnp
  rcases eq_or_lt_of_le h1 with htri | htri
  · have hge : 1 ≤ T.strongVertexSpan := htri ▸ triodSize_le_strongVertexSpan hT
    refine le_antisymm ?_ (htri ▸ hge)
    by_contra hgt
    have h2 : 2 ≤ T.strongVertexSpan := Nat.lt_of_not_ge fun hle ↦ hgt (hle.trans htri.le)
    have hle := strongVertexSpan_le_triodSize hT h2
    omega
  · have h2 : 2 ≤ triodSize T := htri
    exact le_antisymm
      (strongVertexSpan_le_triodSize hT (h2.trans (triodSize_le_strongVertexSpan hT)))
      (triodSize_le_strongVertexSpan hT)

/-- Complete characterization of the strong vertex span of an arbitrary finite tree. -/
theorem strongVertexSpan_eq_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.strongVertexSpan =
      @ite ℕ (Subsingleton V) (Classical.dec _) 0
        (@ite ℕ (IsPathGraph T) (Classical.dec _) 1 (triodSize T)) := by
  split_ifs with hsub hP
  · exact strongVertexSpan_eq_zero_of_subsingleton T
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    exact strongVertexSpan_eq_one_of_isPathGraph hP
  · exact strongVertexSpan_eq_triodSize_of_not_isPathGraph hT hP

end LowerBoundAndFormula

/-! ### 3. Strong Edge Span of Trees -/

section EdgeSpan

universe u
variable {U V W : Type*}

/-- An edge-surjective weak homomorphism from `G` to `H`: a surjective weak homomorphism whose
image covers every edge of `H` via some edge of `G`. -/
def IsEdgeSurjectiveWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) : Prop :=
  IsSurjectiveWeakHom G H f ∧
    ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v

theorem isEdgeSurjectiveWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) :
    IsEdgeSurjectiveWeakHom G H f = (IsSurjectiveWeakHom G H f ∧
      ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v) := rfl

@[simp, grind =] theorem isEdgeSurjectiveWeakHom_iff {G : SimpleGraph W} {H : SimpleGraph V}
    {f : W → V} :
    IsEdgeSurjectiveWeakHom G H f ↔ IsSurjectiveWeakHom G H f ∧
      ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v := Iff.rfl

theorem IsEdgeSurjectiveWeakHom.isSurjectiveWeakHom {G : SimpleGraph W} {H : SimpleGraph V}
    {f : W → V} (hf : IsEdgeSurjectiveWeakHom G H f) : IsSurjectiveWeakHom G H f := hf.1

private lemma isEdgeSurjectiveWeakHom_comp_iso {K : SimpleGraph U} {G : SimpleGraph W}
    {H : SimpleGraph V} {f : W → V} (hf : IsEdgeSurjectiveWeakHom G H f) (e : K ≃g G) :
    IsEdgeSurjectiveWeakHom K H (f ∘ e) := by
  refine ⟨hf.1.comp ⟨IsWeakHom.of_hom e.toHom, e.surjective⟩, fun u v huv ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl, rfl⟩ := hf.2 huv
  exact ⟨e.symm x, e.symm y, e.symm.map_rel_iff.mpr hxy,
    congrArg f (e.apply_symm_apply x), congrArg f (e.apply_symm_apply y)⟩

/-- The strong edge span of a simple graph `H`. -/
noncomputable def strongEdgeSpan (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin n → V),
    1 ≤ n ∧ IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph n) H f ∧
      IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph n) H g ∧ H.pairDistMin f g = d}

theorem strongEdgeSpan_def (H : SimpleGraph V) :
    strongEdgeSpan H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin n → V),
        1 ≤ n ∧ IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph n) H f ∧
          IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph n) H g ∧ H.pairDistMin f g = d} := rfl

/-- Supremum characterization of `strongEdgeSpan` over all path graphs `IsPathGraph P`. -/
theorem strongEdgeSpan_eq_sSup_isPathGraph {V : Type u} (H : SimpleGraph V) :
    strongEdgeSpan H =
      sSup {d : ℕ | ∃ (W : Type u) (P : SimpleGraph W) (f g : W → V),
        IsPathGraph P ∧ IsEdgeSurjectiveWeakHom P H f ∧
          IsEdgeSurjectiveWeakHom P H g ∧ H.pairDistMin f g = d} := by
  rw [strongEdgeSpan_def]; congr 1; ext d
  constructor
  · rintro ⟨n, f, g, hn, hf, hg, rfl⟩
    let P₀ : SimpleGraph (ULift.{u} (Fin n)) := (SimpleGraph.pathGraph n).comap ULift.down
    let e₀ : P₀ ≃g SimpleGraph.pathGraph n := ⟨Equiv.ulift, Iff.rfl⟩
    refine ⟨ULift.{u} (Fin n), P₀, f ∘ e₀, g ∘ e₀, isPathGraph_iff.mpr ⟨n, hn, ⟨e₀⟩⟩,
      isEdgeSurjectiveWeakHom_comp_iso hf e₀, isEdgeSurjectiveWeakHom_comp_iso hg e₀, ?_⟩
    rw [SimpleGraph.pairDistMin_def, SimpleGraph.pairDistMin_def]; congr 1; ext m
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e₀ w, hw⟩, fun ⟨i, hi⟩ ↦ ⟨e₀.symm i, by simpa using hi⟩⟩
  · rintro ⟨W, P, f, g, hP, hf, hg, rfl⟩
    obtain ⟨n, hn, ⟨e⟩⟩ := isPathGraph_iff.mp hP
    refine ⟨n, f ∘ e.symm, g ∘ e.symm, hn, isEdgeSurjectiveWeakHom_comp_iso hf e.symm,
      isEdgeSurjectiveWeakHom_comp_iso hg e.symm, ?_⟩
    rw [SimpleGraph.pairDistMin_def, SimpleGraph.pairDistMin_def]; congr 1; ext m
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨w, hw⟩ ↦ ⟨e w, by simpa using hw⟩⟩

/-- Every finite connected graph satisfies `strongEdgeSpan H ≤ H.strongVertexSpan`. -/
theorem strongEdgeSpan_le_strongVertexSpan [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    strongEdgeSpan H ≤ H.strongVertexSpan := by
  rw [strongEdgeSpan_def]
  refine csSup_le' ?_
  rintro _ ⟨n, f, g, hn, hf, hg, rfl⟩
  exact pairDistMin_le_strongVertexSpan hH (isPathGraph_pathGraph hn)
    hf.isSurjectiveWeakHom hg.isSurjectiveWeakHom

private lemma exists_boundary_edge_of_walk {G : SimpleGraph W} {S : Set V} {f : W → V}
    {x₀ y₀ : W} (w : G.Walk x₀ y₀) (hx : f x₀ ∈ S) (hy : f y₀ ∉ S) :
    ∃ x y : W, G.Adj x y ∧ f x ∈ S ∧ f y ∉ S := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b _ hadj w' ih =>
    by_cases hb : f b ∈ S
    · exact ih hb hy
    · exact ⟨a, b, hadj, hx, hb⟩

/-- Every surjective weak homomorphism from a connected graph onto a tree is edge surjective. -/
theorem isEdgeSurjectiveWeakHom_of_isTree {G : SimpleGraph W} {T : SimpleGraph V} {f : W → V}
    (hG : G.Connected) (hT : T.IsTree) (hf : IsSurjectiveWeakHom G T f) :
    IsEdgeSurjectiveWeakHom G T f := by
  refine ⟨hf, fun u v hadj ↦ ?_⟩
  have hbr : T.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  obtain ⟨x₀, hx₀⟩ := hf.surjective u
  obtain ⟨y₀, hy₀⟩ := hf.surjective v
  obtain ⟨w⟩ := hG x₀ y₀
  have hx_mem : f x₀ ∈ T.bridgeReachSet u v := hx₀ ▸ T.self_mem_bridgeReachSet u v
  have hy_not : f y₀ ∉ T.bridgeReachSet u v := hy₀ ▸ hbr.notMem_bridgeReachSet
  obtain ⟨x, y, hxy, hxS, hyS⟩ := exists_boundary_edge_of_walk w hx_mem hy_not
  have hy_swap : f y ∈ T.bridgeReachSet v u :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr (f y)).mpr hyS
  obtain ⟨hfx, hfy⟩ := hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hxS hy_swap
    (SimpleGraph.adjOrEq_iff.mp (hf.isWeakHom hxy))
  exact ⟨x, y, hxy, hfx, hfy⟩

/-- For any finite tree, the strong edge span equals the strong vertex span. -/
theorem strongEdgeSpan_eq_strongVertexSpan_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : strongEdgeSpan T = T.strongVertexSpan := by
  refine le_antisymm (strongEdgeSpan_le_strongVertexSpan hT.connected) ?_
  obtain ⟨n, f, g, hn, hf, hg, hmin⟩ :=
    exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan hT.connected
  have hP_conn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hf_e := isEdgeSurjectiveWeakHom_of_isTree hP_conn hT hf
  have hg_e := isEdgeSurjectiveWeakHom_of_isTree hP_conn hT hg
  have hbdd : BddAbove {d : ℕ | ∃ (m : ℕ) (f g : Fin m → V),
      1 ≤ m ∧ IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph m) T f ∧
        IsEdgeSurjectiveWeakHom (SimpleGraph.pathGraph m) T g ∧ T.pairDistMin f g = d} :=
    ⟨T.strongVertexSpan, by
      rintro _ ⟨m, f', g', hm, hf', hg', rfl⟩
      exact pairDistMin_le_strongVertexSpan hT.connected (isPathGraph_pathGraph hm)
        hf'.isSurjectiveWeakHom hg'.isSurjectiveWeakHom⟩
  rw [← hmin, strongEdgeSpan_def]
  exact le_csSup hbdd ⟨n, f, g, hn, hf_e, hg_e, rfl⟩

/-- Complete characterization of the strong edge span of an arbitrary finite tree. -/
theorem strongEdgeSpan_eq_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    strongEdgeSpan T =
      @ite ℕ (Subsingleton V) (Classical.dec _) 0
        (@ite ℕ (IsPathGraph T) (Classical.dec _) 1 (triodSize T)) :=
  (strongEdgeSpan_eq_strongVertexSpan_of_isTree hT).trans (strongVertexSpan_eq_of_isTree hT)

end EdgeSpan

/-! ### 4. Perfect Binary Trees and Strengthened Path-Crossing Counterexample -/

section PerfectBinaryTreeWitnesses

/-- Exact triod size of the perfect binary tree $BT_{h + 2}$: $\mathfrak{H}(BT_{h + 2}) = h + 1$. -/
theorem triodSize_perfectBinaryTree_add_two (h : ℕ) :
    triodSize (SimpleGraph.perfectBinaryTree (h + 2)) = h + 1 := by
  let T := SimpleGraph.perfectBinaryTree (h + 2)
  have hT : T.IsTree := SimpleGraph.isTree_perfectBinaryTree (h + 2)
  refine le_antisymm (triodSize_le_iff.mpr fun v ↦ ?_) ?_
  · by_contra hgt
    have hge : h + 2 ≤ triodSizeVertex T v := Nat.lt_of_not_ge hgt
    have hv_ne : v ≠ .root := by
      rintro rfl
      rw [triodSizeVertex_eq_of_degree, SimpleGraph.degree_perfectBinaryTree_root] at hge
      simp at hge
    obtain ⟨C₁, C₂, C₃, h12, h13, h23, h1, h2, h3⟩ :=
      ((le_triodSizeVertex_iff_exists_three hT).mp hge).resolve_left (by omega)
    let C_root : DeletedComponent T v := deletedCompOf hv_ne.symm
    have hex_ne : ∃ C : DeletedComponent T v, C ≠ C_root ∧ h + 2 ≤ C.reach := by
      by_cases hc1 : C₁ = C_root
      · exact ⟨C₂, fun h ↦ h12 (hc1.trans h.symm), h2⟩
      · exact ⟨C₁, hc1, h1⟩
    obtain ⟨C, hC_ne, hC_reach⟩ := hex_ne
    obtain ⟨w, hwC, hw_dist⟩ := C.exists_mem_verts_dist_eq_reach hT.connected
    have hroot_notC : (.root : SimpleGraph.PerfectBinaryTreeVertex (h + 2)) ∉ C.verts :=
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hC_ne.symm)
        (self_mem_verts_deletedCompOf hv_ne.symm)
    have hv_path : v ∈ (hT.uniquePath .root w).support := by
      rw [mem_uniquePath_reverse_iff hT]
      exact C.mem_uniquePath_support_of_mem_verts_of_notMem hT hwC hroot_notC
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_path
    rw [SimpleGraph.dist_perfectBinaryTree_root, SimpleGraph.dist_perfectBinaryTree_root] at hadd
    have hv_pos := SimpleGraph.PerfectBinaryTreeVertex.depth_pos_of_ne_root hv_ne
    have hw_le := w.depth_le
    omega
  · let v₀ : SimpleGraph.PerfectBinaryTreeVertex (h + 2) := .left .root
    let w₁ : SimpleGraph.PerfectBinaryTreeVertex (h + 2) :=
      .right (SimpleGraph.PerfectBinaryTreeVertex.rightmostLeaf (h + 1))
    let w₂ : SimpleGraph.PerfectBinaryTreeVertex (h + 2) :=
      .left (SimpleGraph.PerfectBinaryTreeVertex.leftmostLeaf (h + 1))
    let w₃ : SimpleGraph.PerfectBinaryTreeVertex (h + 2) :=
      .left (SimpleGraph.PerfectBinaryTreeVertex.rightmostLeaf (h + 1))
    have hd1 : T.dist v₀ w₁ = h + 3 := by dsimp only [T, v₀, w₁]; simp
    have hd2 : T.dist v₀ w₂ = h + 1 := by dsimp only [T, v₀, w₂]; simp
    have hd3 : T.dist v₀ w₃ = h + 1 := by dsimp only [T, v₀, w₃]; simp
    have hw₁ : w₁ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd1; omega
    have hw₂ : w₂ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd2; omega
    have hw₃ : w₃ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd3; omega
    have h12_dist : T.dist w₁ w₂ = T.dist w₁ v₀ + T.dist v₀ w₂ := by
      rw [SimpleGraph.dist_comm (u := w₁) (v := v₀), hd1, hd2]; dsimp only [T, w₁, w₂]; simp; omega
    have h13_dist : T.dist w₁ w₃ = T.dist w₁ v₀ + T.dist v₀ w₃ := by
      rw [SimpleGraph.dist_comm (u := w₁) (v := v₀), hd1, hd3]; dsimp only [T, w₁, w₃]; simp; omega
    have h23_dist : T.dist w₂ w₃ = T.dist w₂ v₀ + T.dist v₀ w₃ := by
      rw [SimpleGraph.dist_comm (u := w₂) (v := v₀), hd2, hd3]; dsimp only [T, w₂, w₃]; simp; omega
    have h12 : deletedCompOf (G := T) hw₁ ≠ deletedCompOf (G := T) hw₂ :=
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hw₁ hw₂).mp
        ((hT.isAncestor_iff_dist_add_dist_eq).mpr h12_dist.symm)
    have h13 : deletedCompOf (G := T) hw₁ ≠ deletedCompOf (G := T) hw₃ :=
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hw₁ hw₃).mp
        ((hT.isAncestor_iff_dist_add_dist_eq).mpr h13_dist.symm)
    have h23 : deletedCompOf (G := T) hw₂ ≠ deletedCompOf (G := T) hw₃ :=
      (mem_uniquePath_support_iff_deletedCompOf_ne hT hw₂ hw₃).mp
        ((hT.isAncestor_iff_dist_add_dist_eq).mpr h23_dist.symm)
    have hr1 : T.dist v₀ w₁ ≤ (deletedCompOf (G := T) hw₁).reach :=
      (deletedCompOf (G := T) hw₁).dist_le_reach_of_mem_verts hT.connected
        (self_mem_verts_deletedCompOf hw₁)
    have hr2 : T.dist v₀ w₂ ≤ (deletedCompOf (G := T) hw₂).reach :=
      (deletedCompOf (G := T) hw₂).dist_le_reach_of_mem_verts hT.connected
        (self_mem_verts_deletedCompOf hw₂)
    have hr3 : T.dist v₀ w₃ ≤ (deletedCompOf (G := T) hw₃).reach :=
      (deletedCompOf (G := T) hw₃).dist_le_reach_of_mem_verts hT.connected
        (self_mem_verts_deletedCompOf hw₃)
    exact le_triodSize_of_ne hT h12 h13 h23 (by omega) (by omega) (by omega)

/-- Exact strong vertex span of the perfect binary tree $BT_{h + 2}$:
`(SimpleGraph.perfectBinaryTree (h + 2)).strongVertexSpan = h + 1`. -/
theorem strongVertexSpan_perfectBinaryTree_add_two (h : ℕ) :
    (SimpleGraph.perfectBinaryTree (h + 2)).strongVertexSpan = h + 1 := by
  let T := SimpleGraph.perfectBinaryTree (h + 2)
  have hT : T.IsTree := SimpleGraph.isTree_perfectBinaryTree (h + 2)
  have hnp : ¬ IsPathGraph T := fun hP ↦ by
    have h0 := (triodSize_eq_zero_iff_isPathGraph hT).mpr hP
    rw [triodSize_perfectBinaryTree_add_two] at h0
    omega
  rw [strongVertexSpan_eq_triodSize_of_not_isPathGraph hT hnp, triodSize_perfectBinaryTree_add_two]

/-- The perfect binary tree of height `3` has strong vertex span `2`. -/
theorem strongVertexSpan_perfectBinaryTree_three :
    (SimpleGraph.perfectBinaryTree 3).strongVertexSpan = 2 :=
  strongVertexSpan_perfectBinaryTree_add_two 1

private lemma exists_walk_covering_list {α : Type*} {C : SimpleGraph α} (hC : C.Connected)
    (u₀ : α) (L : List α) : ∃ (v : α) (w : C.Walk u₀ v), ∀ x ∈ L, x ∈ w.support := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons a L' ih =>
    obtain ⟨v, w, hw⟩ := ih
    obtain ⟨p⟩ := hC v a
    refine ⟨a, w.append p, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact SimpleGraph.Walk.end_mem_support _
    · rw [SimpleGraph.Walk.support_append]; exact List.mem_append_left _ (hw x hx')

/-- Surjective counterexample on `SimpleGraph.perfectBinaryTree 3` showing that `B j ≠ A i` is
essential in the path-crossing switching criterion even for surjective traversals realizing
`strongVertexSpan = 2`. -/
theorem not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample :
    ∃ (hT : (SimpleGraph.perfectBinaryTree 3).IsTree),
      2 ≤ (SimpleGraph.perfectBinaryTree 3).strongVertexSpan ∧
      ∃ (n : ℕ) (A B : Fin n → SimpleGraph.PerfectBinaryTreeVertex 3),
        IsSurjectiveWeakHom (SimpleGraph.pathGraph n) (SimpleGraph.perfectBinaryTree 3) A ∧
        IsSurjectiveWeakHom (SimpleGraph.pathGraph n) (SimpleGraph.perfectBinaryTree 3) B ∧
        (∀ t : Fin n, 2 ≤ (SimpleGraph.perfectBinaryTree 3).dist (A t) (B t)) ∧
        ∃ i j : Fin n, i < j ∧ A i = .root ∧ B j = .root ∧
          (∀ t : Fin n, i ≤ t → t < j → B t ∉ (hT.uniquePath (A i) (A t)).support) ∧
          B j ∈ (hT.uniquePath (A i) (A j)).support ∧
          ¬ SwitchesWithAt (SimpleGraph.perfectBinaryTree 3) A B (B j) := by
  let V := SimpleGraph.PerfectBinaryTreeVertex 3
  let T := SimpleGraph.perfectBinaryTree 3
  have hT : T.IsTree := SimpleGraph.isTree_perfectBinaryTree 3
  have hspan : 2 ≤ T.strongVertexSpan := by
    rw [strongVertexSpan_perfectBinaryTree_three]
  let v₀ : V := .left .root
  let v₁ : V := .right (.right (.right .root))
  let v₂ : V := .left (.left (.left .root))
  let v₃ : V := .left (.right (.right .root))
  have hd1 : T.dist v₀ v₁ = 4 := by dsimp only [T, v₀, v₁]; simp
  have hd2 : T.dist v₀ v₂ = 2 := by dsimp only [T, v₀, v₂]; simp
  have hd3 : T.dist v₀ v₃ = 2 := by dsimp only [T, v₀, v₃]; simp
  have hv₁ : v₁ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd1; omega
  have hv₂ : v₂ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd2; omega
  have hv₃ : v₃ ≠ v₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hd3; omega
  let C₁ : DeletedComponent T v₀ := deletedCompOf hv₁
  let C₂ : DeletedComponent T v₀ := deletedCompOf hv₂
  let C₃ : DeletedComponent T v₀ := deletedCompOf hv₃
  have h12_dist : T.dist v₁ v₂ = T.dist v₁ v₀ + T.dist v₀ v₂ := by
    rw [SimpleGraph.dist_comm (u := v₁) (v := v₀), hd1, hd2]; dsimp only [T, v₁, v₂]; simp
  have h13_dist : T.dist v₁ v₃ = T.dist v₁ v₀ + T.dist v₀ v₃ := by
    rw [SimpleGraph.dist_comm (u := v₁) (v := v₀), hd1, hd3]; dsimp only [T, v₁, v₃]; simp
  have h23_dist : T.dist v₂ v₃ = T.dist v₂ v₀ + T.dist v₀ v₃ := by
    rw [SimpleGraph.dist_comm (u := v₂) (v := v₀), hd2, hd3]; dsimp only [T, v₂, v₃]; simp
  have h12 : C₁ ≠ C₂ := (mem_uniquePath_support_iff_deletedCompOf_ne hT hv₁ hv₂).mp
    ((hT.isAncestor_iff_dist_add_dist_eq).mpr h12_dist.symm)
  have h13 : C₁ ≠ C₃ := (mem_uniquePath_support_iff_deletedCompOf_ne hT hv₁ hv₃).mp
    ((hT.isAncestor_iff_dist_add_dist_eq).mpr h13_dist.symm)
  have h23 : C₂ ≠ C₃ := (mem_uniquePath_support_iff_deletedCompOf_ne hT hv₂ hv₃).mp
    ((hT.isAncestor_iff_dist_add_dist_eq).mpr h23_dist.symm)
  let H := triodSubgraph T v₁ v₂ v₃ C₁ C₂ C₃
  have hH_conn := triodSubgraph_connected hT h12 h13 h23 (self_mem_verts_deletedCompOf hv₁)
    (self_mem_verts_deletedCompOf hv₂) (self_mem_verts_deletedCompOf hv₃)
  have hH_span := triodSubgraph_spansBothFactors (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) h12 h13
  have hv₁v₀_mem : (v₁, v₀) ∈ H.verts :=
    triodSubgraph_mem_iff.mpr (Or.inl ⟨rfl, C₁.notMem_verts_self⟩)
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  obtain ⟨zend, w, hw⟩ := exists_walk_covering_list hH_conn.coe ⟨(v₁, v₀), hv₁v₀_mem⟩
    (Finset.univ : Finset H.verts).toList
  let m : ℕ := w.length
  let n : ℕ := 4 + m + 1
  let preA : Fin 5 → V
    | 0 => .root
    | 1 => .right .root
    | 2 => .right (.right .root)
    | 3 => v₁
    | 4 => v₁
  let preB : Fin 5 → V
    | 0 => v₂
    | 1 => .left (.left .root)
    | 2 => .left .root
    | 3 => .root
    | 4 => v₀
  let A : Fin n → V := fun t ↦
    if h : t.1 < 4 then preA ⟨t.1, by omega⟩ else (w.getVert (t.1 - 4)).1.1
  let B : Fin n → V := fun t ↦
    if h : t.1 < 4 then preB ⟨t.1, by omega⟩ else (w.getVert (t.1 - 4)).1.2
  have hA_lt : ∀ t : Fin n, (ht : t.1 < 4) → A t = preA ⟨t.1, by omega⟩ := fun t ht ↦ by
    dsimp only [A]; split_ifs; rfl
  have hB_lt : ∀ t : Fin n, (ht : t.1 < 4) → B t = preB ⟨t.1, by omega⟩ := fun t ht ↦ by
    dsimp only [B]; split_ifs; rfl
  have hA4 : ∀ t : Fin n, 4 ≤ t.1 → A t = (w.getVert (t.1 - 4)).1.1 := fun t ht ↦ by
    dsimp only [A]; split_ifs <;> first | omega | rfl
  have hB4 : ∀ t : Fin n, 4 ≤ t.1 → B t = (w.getVert (t.1 - 4)).1.2 := fun t ht ↦ by
    dsimp only [B]; split_ifs <;> first | omega | rfl
  have hw0 : (w.getVert 0).1 = (v₁, v₀) := congrArg Subtype.val (SimpleGraph.Walk.getVert_zero w)
  have hstep : ∀ t : Fin n, (ht1 : t.1 + 1 < n) →
      (T ⊠ T).AdjOrEq (A t, B t) (A ⟨t.1 + 1, ht1⟩, B ⟨t.1 + 1, ht1⟩) := by
    intro t ht1
    by_cases hlt : t.1 < 3
    · have ht0 : t.1 < 4 := by omega
      have ht1' : t.1 + 1 < 4 := by omega
      rw [hA_lt t ht0, hB_lt t ht0, hA_lt _ ht1', hB_lt _ ht1']
      rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 by omega) with h0 | h0 | h0
      · simp [h0, preA, preB, v₂, SimpleGraph.adjOrEq_iff]; dsimp only [T]; simp
      · simp [h0, preA, preB, SimpleGraph.adjOrEq_iff]; dsimp only [T]; simp
      · simp [h0, preA, preB, v₁, SimpleGraph.adjOrEq_iff]; dsimp only [T]; simp
    · by_cases h3 : t.1 = 3
      · have ht0 : t.1 < 4 := by omega
        have ht4 : 4 ≤ (⟨t.1 + 1, ht1⟩ : Fin n).1 := by dsimp; omega
        rw [hA_lt t ht0, hB_lt t ht0, hA4 _ ht4, hB4 _ ht4]
        change (T ⊠ T).AdjOrEq (preA ⟨t.1, _⟩, preB ⟨t.1, _⟩)
          ((w.getVert (t.1 + 1 - 4)).1.1, (w.getVert (t.1 + 1 - 4)).1.2)
        have hsub : t.1 + 1 - 4 = 0 := by omega
        rw [hsub, hw0]
        simp only [h3, preA, preB, v₁, v₀, SimpleGraph.adjOrEq_iff]
        dsimp only [T]; simp
      · have hge : 4 ≤ t.1 := by omega
        have hadj := w.adj_getVert_succ (by omega : t.1 - 4 < w.length)
        have hsub : t.1 + 1 - 4 = (t.1 - 4) + 1 := by omega
        rw [hA4 t hge, hB4 t hge, hA4 ⟨t.1 + 1, ht1⟩ (by dsimp; omega),
          hB4 ⟨t.1 + 1, ht1⟩ (by dsimp; omega), hsub]
        exact SimpleGraph.adjOrEq_iff.mpr (Or.inl (H.adj_sub hadj))
  have hAB_weak : IsWeakHom (SimpleGraph.pathGraph n) (T ⊠ T) (fun t ↦ (A t, B t)) := by
    intro u v huv
    rw [SimpleGraph.pathGraph_adj] at huv
    rcases huv with h | h
    · have := hstep u (by omega); convert this using 2; exact Fin.ext h.symm
    · have := hstep v (by omega)
      exact SimpleGraph.adjOrEq_symm (by convert this using 2; exact Fin.ext h.symm)
  have hA_weak : IsWeakHom (SimpleGraph.pathGraph n) T A := fun u v huv ↦
    (SimpleGraph.strongProd_adjOrEq_iff.mp (hAB_weak huv)).1
  have hB_weak : IsWeakHom (SimpleGraph.pathGraph n) T B := fun u v huv ↦
    (SimpleGraph.strongProd_adjOrEq_iff.mp (hAB_weak huv)).2
  have hAB_cover : ∀ p ∈ H.verts, ∃ t : Fin n, (A t, B t) = p := fun p hp ↦ by
    obtain ⟨k, hget, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (hw ⟨p, hp⟩ (by simp))
    refine ⟨⟨4 + k, by omega⟩, ?_⟩
    rw [hA4 _ (by dsimp; omega), hB4 _ (by dsimp; omega), show 4 + k - 4 = k by omega]
    exact Prod.ext (congrArg (fun x : H.verts ↦ x.1.1) hget)
      (congrArg (fun x : H.verts ↦ x.1.2) hget)
  have hA_surj : Function.Surjective A := fun x ↦ by
    obtain ⟨y, hy⟩ := (SimpleGraph.Subgraph.spansBothFactors_iff.mp hH_span x).1
    obtain ⟨t, ht⟩ := hAB_cover (x, y) hy
    exact ⟨t, congrArg Prod.fst ht⟩
  have hB_surj : Function.Surjective B := fun y ↦ by
    obtain ⟨x, hx⟩ := (SimpleGraph.Subgraph.spansBothFactors_iff.mp hH_span y).2
    obtain ⟨t, ht⟩ := hAB_cover (x, y) hx
    exact ⟨t, congrArg Prod.snd ht⟩
  have hdist : ∀ t : Fin n, 2 ≤ T.dist (A t) (B t) := fun t ↦ by
    by_cases ht : t.1 < 4
    · rw [hA_lt t ht, hB_lt t ht]
      rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 by omega) with h0 | h0 | h0 | h0
      · dsimp only [T, preA, preB, v₂]; simp [h0]
      · dsimp only [T, preA, preB]; simp [h0]
      · dsimp only [T, preA, preB]; simp [h0]
      · dsimp only [T, preA, preB, v₁]; simp [h0]
    · have hge : 4 ≤ t.1 := by omega
      rw [hA4 t hge, hB4 t hge]
      exact triodSubgraph_le_dist hT (self_mem_verts_deletedCompOf hv₁)
        (self_mem_verts_deletedCompOf hv₂) (self_mem_verts_deletedCompOf hv₃)
        (by omega) (by omega) (by omega) (w.getVert (t.1 - 4)).2
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨3, by omega⟩
  have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; omega)
  have hAi : A i = .root := hA_lt i (by dsimp [i]; omega)
  have hBj : B j = .root := hB_lt j (by dsimp [j]; omega)
  have h01 : T.Adj (.root : V) (.right .root) := by dsimp only [T]; simp
  have h12' : T.Adj (.right .root : V) (.right (.right .root)) := by dsimp only [T]; simp
  have hp01 : hT.uniquePath (.root : V) (.right .root) = .cons h01 .nil :=
    (hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' (by simp))).symm
  have hp02 : hT.uniquePath (.root : V) (.right (.right .root)) =
      .cons h01 (.cons h12' .nil) :=
    (hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' (by simp))).symm
  have h1 : ∀ t : Fin n, i ≤ t → t < j → B t ∉ (hT.uniquePath (A i) (A t)).support := by
    intro t _ hlt
    have ht3 : t.1 < 3 := hlt
    have ht4 : t.1 < 4 := by omega
    rw [hAi, hA_lt t ht4, hB_lt t ht4]
    rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 by omega) with h0 | h0 | h0
    · have hpt : (⟨t.1, by omega⟩ : Fin 5) = 0 := Fin.ext h0
      rw [hpt]; dsimp only [preA, preB, v₂]; simp
    · have hpt : (⟨t.1, by omega⟩ : Fin 5) = 1 := Fin.ext h0
      rw [hpt]; dsimp only [preA, preB]; rw [hp01]; simp
    · have hpt : (⟨t.1, by omega⟩ : Fin 5) = 2 := Fin.ext h0
      rw [hpt]; dsimp only [preA, preB]; rw [hp02]; simp
  have h2 : B j ∈ (hT.uniquePath (A i) (A j)).support := by
    rw [hAi, hBj]; exact (hT.uniquePath .root (A j)).start_mem_support
  have hnot : ¬ SwitchesWithAt T A B (B j) := by
    intro hsw
    rw [hBj] at hsw
    rcases hsw with ⟨Cα, Cβ, Cγ, hαβ, hαγ, hβγ, -⟩
    let e := (treeNeighborEquivDeletedComponent hT (.root : V)).symm
    let _ : Fintype ↥(T.neighborSet .root) := Fintype.ofFinite _
    let S3 : Finset ↥(T.neighborSet (.root : V)) := {e Cα, e Cβ, e Cγ}
    have hcard : S3.card = 3 := Finset.card_eq_three.mpr
      ⟨e Cα, e Cβ, e Cγ, e.injective.ne hαβ, e.injective.ne hαγ, e.injective.ne hβγ, rfl⟩
    have hle_univ := Finset.card_le_univ S3
    rw [SimpleGraph.card_neighborSet_eq_degree] at hle_univ
    dsimp only [T] at hle_univ
    have hdeg : (SimpleGraph.perfectBinaryTree 3).degree .root = 2 := by
      convert SimpleGraph.degree_perfectBinaryTree_root 3; simp
    rw [hdeg] at hle_univ
    omega
  exact ⟨hT, hspan, n, A, B, ⟨hA_weak, hA_surj⟩, ⟨hB_weak, hB_surj⟩, hdist, i, j, hij,
    hAi, hBj, h1, h2, hnot⟩

end PerfectBinaryTreeWitnesses

end Papers.arxiv_2412_03266
