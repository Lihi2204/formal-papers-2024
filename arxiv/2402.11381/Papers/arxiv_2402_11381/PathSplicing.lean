/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic
public import Papers.arxiv_2402_11381.Weld
public import Papers.arxiv_2402_11381.LayerExtension

/-!
# Multi-Layer Path Splitting, Splicing, and Cross-Layer Matching

This module provides reusable path-gluing, interior path-splitting, single-layer paired disjoint
path cover extraction, and greedy cross-layer matching selection lemmas on bipartite graph welds
(`IsWeld`), used in the inductive step and base cases of `arXiv:2402.11381`.

## Main declarations

* `Papers.arxiv_2402_11381.edgeWalk`, `Papers.arxiv_2402_11381.glue2`,
  `Papers.arxiv_2402_11381.glue3`, `Papers.arxiv_2402_11381.glue4`: single-edge walks and
  multi-segment path concatenation across cross-layer edges with `@[simp]` support lemmas.
* `Papers.arxiv_2402_11381.IsWeld.disjoint_support_of_layers`,
  `Papers.arxiv_2402_11381.layer_pdpc_walks`,
  `Papers.arxiv_2402_11381.layer_ham_path_of_opp_color`,
  `Papers.arxiv_2402_11381.cross_layer_ham_path`: extracting simple paths from side-prescribed
  paired path covers on individual weld layers.
* `Papers.arxiv_2402_11381.split_path_at_two_opp_color`,
  `Papers.arxiv_2402_11381.split_path_at_black_interior`,
  `Papers.arxiv_2402_11381.split_path_at_white_interior`,
  `Papers.arxiv_2402_11381.split_first_edge_of_opp_color`,
  `Papers.arxiv_2402_11381.split_last_edge_of_opp_color`: bipartite simple-path splitting lemmas
  at one or two interior vertices or at initial/final edges.
* `Papers.arxiv_2402_11381.layerWeight`,
  `Papers.arxiv_2402_11381.layerWeight_def`,
  `Papers.arxiv_2402_11381.layerWeight_comm`,
  `Papers.arxiv_2402_11381.layerWeight_comp_equiv`,
  `Papers.arxiv_2402_11381.exists_cross_layer_matching`: layer weights, basic weight symmetries,
  and greedy inductive selection of distinct cross-layer matching pairs `(v_i, u_i)` avoiding
  endpoint sets and cross-layer neighborhoods.

## Source correspondence

* `main.tex`:
  * Path concatenation notation $u \sim v$ across cross-layer edges (`edgeWalk`, `glue2`, `glue3`,
    `glue4`).
  * Layer path extraction and Hamiltonian path construction between opposite-color cross-layer
    neighbors (`layer_pdpc_walks`, `cross_layer_ham_path`).
  * Splitting paths at interior vertices in Cases 2–6 (`split_path_at_two_opp_color`,
    `split_path_at_black_interior`, `split_path_at_white_interior`).
  * Inductive selection of cross-layer pairs $(v_i, u_i)$ under weight bounds $w_j + w_{j^*} - 2 <
    2n - 1$ (`exists_cross_layer_matching`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section WalkGluing

variable {V : Type*} {G : SimpleGraph V}

/-- The single-edge walk `u — v` from an adjacency `hadj : G.Adj u v`. -/
def edgeWalk {u v : V} (hadj : G.Adj u v) : G.Walk u v :=
  Walk.cons hadj Walk.nil

@[simp]
lemma support_edgeWalk {u v : V} (hadj : G.Adj u v) :
    (edgeWalk hadj).support = [u, v] :=
  rfl

lemma isPath_edgeWalk {u v : V} (hadj : G.Adj u v) : (edgeWalk hadj).IsPath :=
  (Walk.cons_isPath_iff hadj Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩

/-- Concatenating two walks across a bridging edge `hadj : G.Adj b c`. -/
def glue2 {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) (hadj : G.Adj b c) : G.Walk a d :=
  p.append (.cons hadj q)

@[simp]
lemma mem_support_glue2 {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) (hadj : G.Adj b c)
    (v : V) :
    v ∈ (glue2 p q hadj).support ↔ v ∈ p.support ∨ v ∈ q.support :=
  Walk.mem_support_append_cons_iff p hadj q

lemma isPath_glue2 {a b c d : V} {p : G.Walk a b} {q : G.Walk c d} (hp : p.IsPath)
    (hq : q.IsPath) (hadj : G.Adj b c) (hdisj : p.support.Disjoint q.support) :
    (glue2 p q hadj).IsPath :=
  Walk.IsPath.append_cons_of_disjoint hp hq hadj hdisj

lemma disjoint_glue2_left {a b c d : V} {p : G.Walk a b} {q : G.Walk c d} {hadj : G.Adj b c}
    {l : List V} (hp : p.support.Disjoint l) (hq : q.support.Disjoint l) :
    (glue2 p q hadj).support.Disjoint l :=
  List.disjoint_left.mpr fun v hv hvl ↦
    (mem_support_glue2 p q hadj v).mp hv |>.elim (fun h ↦ List.disjoint_left.mp hp h hvl)
      (fun h ↦ List.disjoint_left.mp hq h hvl)

lemma disjoint_glue2_right {a b c d : V} {p : G.Walk a b} {q : G.Walk c d} {hadj : G.Adj b c}
    {l : List V} (hp : l.Disjoint p.support) (hq : l.Disjoint q.support) :
    l.Disjoint (glue2 p q hadj).support :=
  (disjoint_glue2_left hp.symm hq.symm).symm

/-- Concatenating three walks across two bridging edges. -/
def glue3 {a₁ b₁ a₂ b₂ a₃ b₃ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (p₃ : G.Walk a₃ b₃) (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃) : G.Walk a₁ b₃ :=
  glue2 (glue2 p₁ p₂ h₁₂) p₃ h₂₃

@[simp]
lemma mem_support_glue3 {a₁ b₁ a₂ b₂ a₃ b₃ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (p₃ : G.Walk a₃ b₃) (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃) (v : V) :
    v ∈ (glue3 p₁ p₂ p₃ h₁₂ h₂₃).support ↔
      v ∈ p₁.support ∨ v ∈ p₂.support ∨ v ∈ p₃.support := by
  simp only [glue3, mem_support_glue2, or_assoc]

lemma isPath_glue3 {a₁ b₁ a₂ b₂ a₃ b₃ : V} {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂}
    {p₃ : G.Walk a₃ b₃} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃)
    (d₁₂ : p₁.support.Disjoint p₂.support) (d₁₃ : p₁.support.Disjoint p₃.support)
    (d₂₃ : p₂.support.Disjoint p₃.support) :
    (glue3 p₁ p₂ p₃ h₁₂ h₂₃).IsPath :=
  isPath_glue2 (isPath_glue2 hp₁ hp₂ h₁₂ d₁₂) hp₃ h₂₃ (disjoint_glue2_left d₁₃ d₂₃)

/-- Concatenating four walks across three bridging edges. -/
def glue4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (p₃ : G.Walk a₃ b₃) (p₄ : G.Walk a₄ b₄)
    (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃) (h₃₄ : G.Adj b₃ a₄) : G.Walk a₁ b₄ :=
  glue2 (glue3 p₁ p₂ p₃ h₁₂ h₂₃) p₄ h₃₄

@[simp]
lemma mem_support_glue4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (p₃ : G.Walk a₃ b₃) (p₄ : G.Walk a₄ b₄)
    (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃) (h₃₄ : G.Adj b₃ a₄) (v : V) :
    v ∈ (glue4 p₁ p₂ p₃ p₄ h₁₂ h₂₃ h₃₄).support ↔
      v ∈ p₁.support ∨ v ∈ p₂.support ∨ v ∈ p₃.support ∨ v ∈ p₄.support := by
  simp only [glue4, mem_support_glue2, mem_support_glue3, or_assoc]

lemma isPath_glue4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V} {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂}
    {p₃ : G.Walk a₃ b₃} {p₄ : G.Walk a₄ b₄}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath) (hp₄ : p₄.IsPath)
    (h₁₂ : G.Adj b₁ a₂) (h₂₃ : G.Adj b₂ a₃) (h₃₄ : G.Adj b₃ a₄)
    (d₁₂ : p₁.support.Disjoint p₂.support) (d₁₃ : p₁.support.Disjoint p₃.support)
    (d₁₄ : p₁.support.Disjoint p₄.support) (d₂₃ : p₂.support.Disjoint p₃.support)
    (d₂₄ : p₂.support.Disjoint p₄.support) (d₃₄ : p₃.support.Disjoint p₄.support) :
    (glue4 p₁ p₂ p₃ p₄ h₁₂ h₂₃ h₃₄).IsPath :=
  isPath_glue2 (isPath_glue3 hp₁ hp₂ hp₃ h₁₂ h₂₃ d₁₂ d₁₃ d₂₃) hp₄ h₃₄
    (disjoint_glue2_left (disjoint_glue2_left d₁₄ d₂₄) d₃₄)

end WalkGluing

section LayerExtraction

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- Two walks whose supports lie in distinct weld layers `L i` and `L j` (`i ≠ j`) are
vertex-disjoint. -/
theorem IsWeld.disjoint_support_of_layers (hw : IsWeld G L) {i j : ι} (hij : i ≠ j)
    {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : ∀ v ∈ p.support, v ∈ L i) (hq : ∀ v ∈ q.support, v ∈ L j) :
    p.support.Disjoint q.support :=
  List.disjoint_left.mpr fun v hvp hvq ↦
    Set.disjoint_left.mp (hw.pairwise_disjoint hij) (hp v hvp) (hq v hvq)

/-- Extracting a family of `k` disjoint simple paths covering layer `L j` from side-prescribed
`k`-PDPC coverability of `G.induce (L j)`. -/
theorem layer_pdpc_walks {V₁ V₂ : Set V} {j : ι} {k : ℕ}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k)
    {s t : Fin k → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_mem : ∀ r, s r ∈ L j) (ht_mem : ∀ r, t r ∈ L j)
    (hs_V₁ : ∀ r, s r ∈ V₁) (ht_V₂ : ∀ r, t r ∈ V₂) :
    ∃ P : ∀ r : Fin k, G.Walk (s r) (t r),
      (∀ r, (P r).IsPath) ∧ Pairwise (fun r₁ r₂ ↦ (P r₁).support.Disjoint (P r₂).support) ∧
        (∀ r, ∀ v ∈ (P r).support, v ∈ L j) ∧ ∀ v ∈ L j, ∃ r, v ∈ (P r).support := by
  let s' : Fin k → ↥(L j) := fun r ↦ ⟨s r, hs_mem r⟩
  let t' : Fin k → ↥(L j) := fun r ↦ ⟨t r, ht_mem r⟩
  have hs'_inj : s'.Injective := fun a b h ↦ hs_inj (congrArg Subtype.val h)
  have ht'_inj : t'.Injective := fun a b h ↦ ht_inj (congrArg Subtype.val h)
  have hpdpc := hcov.2 s' t' hs'_inj ht'_inj hs_V₁ ht_V₂
  obtain ⟨_, _, _, P, hP, hdisj, hsub, hcov_L⟩ := hasPairedPathCover_map_induce hpdpc
  exact ⟨P, hP, hdisj, hsub, hcov_L⟩

/-- Extracting a Hamiltonian path in layer `L j` between any two vertices `u, v ∈ L j` of opposite
colors from side-prescribed `1`-PDPC coverability of `G.induce (L j)`. -/
theorem layer_ham_path_of_opp_color {V₁ V₂ : Set V} {j : ι}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    {u v : V} (hu : u ∈ L j) (hv : v ∈ L j)
    (hopp : (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)) :
    ∃ P : G.Walk u v, P.IsPath ∧
      (∀ w ∈ P.support, w ∈ L j) ∧ (∀ w ∈ L j, w ∈ P.support) := by
  rcases hopp with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
  · obtain ⟨P, hP, _, hsub, hcov_L⟩ := layer_pdpc_walks hcov
      (s := fun _ : Fin 1 ↦ u) (t := fun _ : Fin 1 ↦ v)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hu₁) (fun _ ↦ hv₂)
    exact ⟨P 0, hP 0, hsub 0, fun w hw ↦ by
      obtain ⟨r, hr⟩ := hcov_L w hw; rwa [Subsingleton.elim r 0] at hr⟩
  · obtain ⟨P, hP, _, hsub, hcov_L⟩ := layer_pdpc_walks hcov
      (s := fun _ : Fin 1 ↦ v) (t := fun _ : Fin 1 ↦ u)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun _ ↦ hv) (fun _ ↦ hu) (fun _ ↦ hv₁) (fun _ ↦ hu₂)
    refine ⟨(P 0).reverse, (hP 0).reverse,
      fun w hw ↦ hsub 0 w (by simpa [Walk.support_reverse] using hw),
      fun w hw ↦ ?_⟩
    obtain ⟨r, hr⟩ := hcov_L w hw
    rw [Subsingleton.elim r 0] at hr
    simpa [Walk.support_reverse] using hr

/-- Cross-layer neighbors in `L j` (`j ≠ i`) of two opposite-color vertices `x, y ∈ L i` also
have opposite colors and are adjacent to `x` and `y`. -/
theorem layerNeighbor_opp_color (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {i j : ι} (hij : i ≠ j) {x y : V}
    (hx : x ∈ L i) (hy : y ∈ L i)
    (hopp : (x ∈ V₁ ∧ y ∈ V₂) ∨ (x ∈ V₂ ∧ y ∈ V₁)) :
    G.Adj x (hw.layerNeighbor x j) ∧ G.Adj y (hw.layerNeighbor y j) ∧
      ((hw.layerNeighbor x j ∈ V₁ ∧ hw.layerNeighbor y j ∈ V₂) ∨
        (hw.layerNeighbor x j ∈ V₂ ∧ hw.layerNeighbor y j ∈ V₁)) := by
  have hji_x : j ≠ hw.layerIndex x := by rw [hw.layerIndex_eq_iff.mpr hx]; exact hij.symm
  have hji_y : j ≠ hw.layerIndex y := by rw [hw.layerIndex_eq_iff.mpr hy]; exact hij.symm
  refine ⟨hw.adj_layerNeighbor hji_x, hw.adj_layerNeighbor hji_y, ?_⟩
  rcases hopp with ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
  · exact Or.inr ⟨hbip.mem_of_mem_adj hx₁ (hw.adj_layerNeighbor hji_x),
      hbip.mem_of_mem_adj' hy₂ (hw.adj_layerNeighbor hji_y)⟩
  · exact Or.inl ⟨hbip.mem_of_mem_adj' hx₂ (hw.adj_layerNeighbor hji_x),
      hbip.mem_of_mem_adj hy₁ (hw.adj_layerNeighbor hji_y)⟩

/-- Hamiltonian path in layer `L j` (`j ≠ i`) between the cross-layer neighbors of two
opposite-color vertices `x, y ∈ L i`. -/
theorem cross_layer_ham_path (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {i j : ι} (hij : i ≠ j)
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    {x y : V} (hx : x ∈ L i) (hy : y ∈ L i)
    (hopp : (x ∈ V₁ ∧ y ∈ V₂) ∨ (x ∈ V₂ ∧ y ∈ V₁)) :
    ∃ P : G.Walk (hw.layerNeighbor x j) (hw.layerNeighbor y j),
      G.Adj x (hw.layerNeighbor x j) ∧ G.Adj y (hw.layerNeighbor y j) ∧
      P.IsPath ∧ (∀ w ∈ P.support, w ∈ L j) ∧ (∀ w ∈ L j, w ∈ P.support) := by
  obtain ⟨hadjx, hadjy, hopp'⟩ := layerNeighbor_opp_color hw hbip hij hx hy hopp
  obtain ⟨P, hP, hsub, hcov_L⟩ := layer_ham_path_of_opp_color hcov
    (hw.layerNeighbor_mem x j) (hw.layerNeighbor_mem y j) hopp'
  exact ⟨P, hadjx, hadjy, hP, hsub, hcov_L⟩

end LayerExtraction

section BipartitePathSplitting

variable {V : Type*} {G : SimpleGraph V}

/-- Initial step of a path `P : G.Walk a b` between opposite-color endpoints (`a ∈ V₁`, `b ∈ V₂`):
splits `P` into its first edge `a — v` (`v ∈ V₂`) and a disjoint path `v ~ b` avoiding `a`. -/
theorem split_first_edge_of_opp_color {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₂) {P : G.Walk a b} (hP : P.IsPath) :
    ∃ (v : V) (_ : G.Adj a v) (Q : G.Walk v b),
      v ∈ V₂ ∧ Q.IsPath ∧ a ∉ Q.support ∧
        ∀ w, w ∈ P.support ↔ w = a ∨ w ∈ Q.support := by
  cases P with
  | nil => exact absurd hb (Set.disjoint_left.mp hbip.disjoint ha)
  | @cons _ v _ hav Q =>
    have hcons := (Walk.cons_isPath_iff hav Q).mp hP
    exact ⟨v, hav, Q, hbip.mem_of_mem_adj ha hav, hcons.1, hcons.2,
      fun w ↦ by simp [Walk.support_cons]⟩

/-- Final step of a path `P : G.Walk a b` between opposite-color endpoints (`a ∈ V₁`, `b ∈ V₂`):
splits `P` into a path `a ~ u` (`u ∈ V₁`) avoiding `b` and its final edge `u — b`. -/
theorem split_last_edge_of_opp_color {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₂) {P : G.Walk a b} (hP : P.IsPath) :
    ∃ (u : V) (_ : G.Adj u b) (Q : G.Walk a u),
      u ∈ V₁ ∧ Q.IsPath ∧ b ∉ Q.support ∧
        ∀ w, w ∈ P.support ↔ w ∈ Q.support ∨ w = b := by
  obtain ⟨u, hbu, Qrev, hu₁, hQrev, hb_not, hsupp⟩ :=
    split_first_edge_of_opp_color hbip.symm hb ha hP.reverse
  refine ⟨u, hbu.symm, Qrev.reverse, hu₁, hQrev.reverse,
    by simpa [Walk.support_reverse] using hb_not, fun w ↦ ?_⟩
  have hw := hsupp w
  simp only [Walk.support_reverse, List.mem_reverse] at hw ⊢
  tauto

/-- Splitting a bipartite path `P : G.Walk a b` (`a ∈ V₁`, `b ∈ V₂`) at two interior vertices
`s₀ ∈ V₁` (`s₀ ≠ a`) and `t₀ ∈ V₂` (`t₀ ≠ b`) into three pairwise disjoint paths `a ~ x`,
`y ~ b`, and `s₀ ~ t₀`, where `x` and `y` have opposite colors. -/
theorem split_path_at_two_opp_color {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    {a b s₀ t₀ : V} (ha : a ∈ V₁) (hb : b ∈ V₂) (hs₀ : s₀ ∈ V₁) (ht₀ : t₀ ∈ V₂)
    {P : G.Walk a b} (hP : P.IsPath)
    (hs₀_mem : s₀ ∈ P.support) (ht₀_mem : t₀ ∈ P.support)
    (hs₀_ne : s₀ ≠ a) (ht₀_ne : t₀ ≠ b) :
    ∃ (x y : V) (A₁ : G.Walk a x) (A₂ : G.Walk y b) (M : G.Walk s₀ t₀),
      ((x ∈ V₁ ∧ y ∈ V₂) ∨ (x ∈ V₂ ∧ y ∈ V₁)) ∧
      A₁.IsPath ∧ A₂.IsPath ∧ M.IsPath ∧
      A₁.support.Disjoint A₂.support ∧ A₁.support.Disjoint M.support ∧
      A₂.support.Disjoint M.support ∧
      ∀ w, w ∈ P.support ↔ w ∈ A₁.support ∨ w ∈ A₂.support ∨ w ∈ M.support := by
  obtain ⟨u', hu's, Q₁, Q₂, -, hQ₁, hQ₂, hdisj₁₂, hsupp₁₂⟩ :=
    hP.split_before_mem hs₀_mem hs₀_ne
  rcases (hsupp₁₂ t₀).mp ht₀_mem with ht₀_Q₁ | ht₀_Q₂
  · have ht₀_ne_a : t₀ ≠ a := fun hEq ↦ Set.disjoint_left.mp hbip.disjoint ha (hEq ▸ ht₀)
    obtain ⟨x, hxt, R₁, R₂, -, hR₁, hR₂, hdisjR, hsuppR⟩ :=
      hQ₁.split_before_mem ht₀_Q₁ ht₀_ne_a
    have hx₁ : x ∈ V₁ := hbip.mem_of_mem_adj' ht₀ hxt.symm
    obtain ⟨y, _, Q₂', hy₂, hQ₂', hs₀_not_Q₂', hsuppQ₂⟩ :=
      split_first_edge_of_opp_color hbip hs₀ hb hQ₂
    have hs₀_not_R₂ : s₀ ∉ R₂.support := fun hs₀_R₂ ↦
      hdisj₁₂ ((hsuppR s₀).mpr (Or.inr hs₀_R₂)) (Walk.start_mem_support Q₂)
    let Mrev : G.Walk t₀ s₀ := glue2 R₂ (Walk.nil : G.Walk s₀ s₀) hu's
    have hMrev : Mrev.IsPath :=
      isPath_glue2 hR₂ Walk.IsPath.nil hu's
        (List.disjoint_left.mpr fun w hwR₂ hws ↦
          hs₀_not_R₂ ((List.mem_singleton.mp hws) ▸ hwR₂))
    have hMrev_supp : ∀ w, w ∈ Mrev.support ↔ w ∈ R₂.support ∨ w = s₀ := fun w ↦ by
      simp [Mrev, mem_support_glue2]
    refine ⟨x, y, R₁, Q₂', Mrev.reverse, Or.inl ⟨hx₁, hy₂⟩, hR₁, hQ₂', hMrev.reverse,
      fun w hw₁ hw₂ ↦ hdisj₁₂ ((hsuppR w).mpr (Or.inl hw₁)) ((hsuppQ₂ w).mpr (Or.inr hw₂)),
      fun w hw₁ hwM ↦ ?_,
      fun w hw₂ hwM ↦ ?_,
      fun w ↦ ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse, hMrev_supp w] at hwM
      rcases hwM with hwR₂ | hw_eq
      · exact hdisjR hw₁ hwR₂
      · exact hdisj₁₂ ((hsuppR s₀).mpr (Or.inl (hw_eq ▸ hw₁))) (Walk.start_mem_support Q₂)
    · rw [Walk.support_reverse, List.mem_reverse, hMrev_supp w] at hwM
      rcases hwM with hwR₂ | hw_eq
      · exact hdisj₁₂ ((hsuppR w).mpr (Or.inr hwR₂)) ((hsuppQ₂ w).mpr (Or.inr hw₂))
      · exact hs₀_not_Q₂' (hw_eq ▸ hw₂)
    · rw [hsupp₁₂ w, hsuppR w, hsuppQ₂ w, Walk.support_reverse, List.mem_reverse, hMrev_supp w]
      tauto
  · have hu'₂ : u' ∈ V₂ := hbip.mem_of_mem_adj hs₀ hu's.symm
    obtain ⟨y, hty, R₁, R₂, -, hR₁, hR₂, hdisjR, hsuppR⟩ :=
      hQ₂.split_after_mem ht₀_Q₂ ht₀_ne
    have hy₁ : y ∈ V₁ := hbip.mem_of_mem_adj' ht₀ hty
    refine ⟨u', y, Q₁, R₂, R₁, Or.inr ⟨hu'₂, hy₁⟩, hQ₁, hR₂, hR₁,
      fun w hw₁ hw₂ ↦ hdisj₁₂ hw₁ ((hsuppR w).mpr (Or.inr hw₂)),
      fun w hw₁ hw₂ ↦ hdisj₁₂ hw₁ ((hsuppR w).mpr (Or.inl hw₂)),
      hdisjR.symm,
      fun w ↦ by rw [hsupp₁₂ w, hsuppR w]; tauto⟩

/-- Splitting a bipartite path `P : G.Walk a b` with `a ∈ V₁` at a black interior vertex
`z ∈ V₁` (`z ≠ a`, `z ≠ b`) into `a ~ u₀ — v_n — z — v₀ ~ b`, where `u₀ ∈ V₁`, `v_n, v₀ ∈ V₂`,
and `a ~ u₀`, `[v_n, z]`, `v₀ ~ b` are pairwise vertex-disjoint. -/
theorem split_path_at_black_interior {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    {a b z : V} (ha : a ∈ V₁) (hz : z ∈ V₁) {P : G.Walk a b} (hP : P.IsPath)
    (hz_mem : z ∈ P.support) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ (u₀ v_n v₀ : V) (Q₁ : G.Walk a u₀) (Q₂ : G.Walk v₀ b),
      G.Adj u₀ v_n ∧ G.Adj v_n z ∧ G.Adj z v₀ ∧
      u₀ ∈ V₁ ∧ v_n ∈ V₂ ∧ v₀ ∈ V₂ ∧
      Q₁.IsPath ∧ Q₂.IsPath ∧
      Q₁.support.Disjoint Q₂.support ∧
      Q₁.support.Disjoint [v_n, z] ∧
      Q₂.support.Disjoint [v_n, z] ∧
      ∀ w, w ∈ P.support ↔ w ∈ Q₁.support ∨ w ∈ [v_n, z] ∨ w ∈ Q₂.support := by
  obtain ⟨v_n, v₀, hvz, hzv, P₁, Q₂, hP₁, hQ₂, hdisj₁₂, hz_not₁, hz_not₂, hsupp⟩ :=
    hP.split_at_interior hz_mem hza hzb
  have hvn₂ : v_n ∈ V₂ := hbip.mem_of_mem_adj hz hvz.symm
  have hv₀₂ : v₀ ∈ V₂ := hbip.mem_of_mem_adj hz hzv
  obtain ⟨u₀, hu₀v, Q₁, hu₀₁, hQ₁, hvn_not₁, hsupp₁⟩ :=
    split_last_edge_of_opp_color hbip ha hvn₂ hP₁
  have hz_not_Q₁ : z ∉ Q₁.support := fun hz₁ ↦ hz_not₁ ((hsupp₁ z).mpr (Or.inl hz₁))
  refine ⟨u₀, v_n, v₀, Q₁, Q₂, hu₀v, hvz, hzv, hu₀₁, hvn₂, hv₀₂, hQ₁, hQ₂,
    fun w hw₁ hw₂ ↦ hdisj₁₂ ((hsupp₁ w).mpr (Or.inl hw₁)) hw₂,
    List.disjoint_left.mpr fun w hw₁ hwv ↦ ?_,
    List.disjoint_left.mpr fun w hw₂ hwv ↦ ?_,
    fun w ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwv
    rcases hwv with hw_eq | hw_eq
    exacts [hvn_not₁ (hw_eq ▸ hw₁), hz_not_Q₁ (hw_eq ▸ hw₁)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwv
    rcases hwv with hw_eq | hw_eq
    · exact hdisj₁₂ ((hsupp₁ v_n).mpr (Or.inr rfl)) (hw_eq ▸ hw₂)
    · exact hz_not₂ (hw_eq ▸ hw₂)
  · rw [hsupp w, hsupp₁ w]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- Splitting a bipartite path `P : G.Walk a b` with `b ∈ V₂` at a white interior vertex
`w ∈ V₂` (`w ≠ a`, `w ≠ b`) into `a ~ u₀ — w — u_n — v₀ ~ b`, where `u₀, u_n ∈ V₁`, `v₀ ∈ V₂`,
and `a ~ u₀`, `[w, u_n]`, `v₀ ~ b` are pairwise vertex-disjoint. -/
theorem split_path_at_white_interior {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂)
    {a b x : V} (hb : b ∈ V₂) (hx : x ∈ V₂) {P : G.Walk a b} (hP : P.IsPath)
    (hx_mem : x ∈ P.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ (u₀ u_n v₀ : V) (Q₁ : G.Walk a u₀) (Q₂ : G.Walk v₀ b),
      G.Adj u₀ x ∧ G.Adj x u_n ∧ G.Adj u_n v₀ ∧
      u₀ ∈ V₁ ∧ u_n ∈ V₁ ∧ v₀ ∈ V₂ ∧
      Q₁.IsPath ∧ Q₂.IsPath ∧
      Q₁.support.Disjoint Q₂.support ∧
      Q₁.support.Disjoint [x, u_n] ∧
      Q₂.support.Disjoint [x, u_n] ∧
      ∀ w, w ∈ P.support ↔ w ∈ Q₁.support ∨ w ∈ [x, u_n] ∨ w ∈ Q₂.support := by
  have hx_rev : x ∈ P.reverse.support := by simpa [Walk.support_reverse] using hx_mem
  obtain ⟨v₀, u_n, u₀, R₂, R₁, hv₀u, hux, hxu₀, hv₀₂, hu_n₁, hu₀₁, hR₂, hR₁,
      hdisjR, hdisj₂, hdisj₁, hsupp⟩ :=
    split_path_at_black_interior hbip.symm hb hx hP.reverse hx_rev hxb hxa
  refine ⟨u₀, u_n, v₀, R₁.reverse, R₂.reverse, hxu₀.symm, hux.symm, hv₀u.symm,
    hu₀₁, hu_n₁, hv₀₂, hR₁.reverse, hR₂.reverse,
    fun w hw₁ hw₂ ↦ hdisjR (by simpa [Walk.support_reverse] using hw₂)
      (by simpa [Walk.support_reverse] using hw₁),
    List.disjoint_left.mpr fun w hw₁ hwx ↦ ?_,
    List.disjoint_left.mpr fun w hw₂ hwx ↦ ?_,
    fun w ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwx
    rw [Walk.support_reverse, List.mem_reverse] at hw₁
    exact List.disjoint_left.mp hdisj₁ hw₁ (by simp [hwx.symm])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwx
    rw [Walk.support_reverse, List.mem_reverse] at hw₂
    exact List.disjoint_left.mp hdisj₂ hw₂ (by simp [hwx.symm])
  · have hw := hsupp w
    simp only [Walk.support_reverse, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    tauto

end BipartitePathSplitting

section CrossLayerMatching

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- The layer weight `w_j = |{i : Fin n | (s i ∈ L j) ∨ (t i ∈ L j)}|`. -/
noncomputable def layerWeight {n : ℕ} (L : ι → Set V) (s t : Fin n → V) (j : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j ∨ t i ∈ L j).card

/-- Definitional formula for `layerWeight`. -/
theorem layerWeight_def {n : ℕ} (L : ι → Set V) (s t : Fin n → V) (j : ι)
    [DecidablePred fun i : Fin n ↦ s i ∈ L j ∨ t i ∈ L j] :
    layerWeight L s t j = (Finset.univ.filter fun i : Fin n ↦ s i ∈ L j ∨ t i ∈ L j).card := by
  unfold layerWeight
  congr 1
  ext i
  simp

/-- Symmetry of `layerWeight` under swapping the source and target endpoint tuples. -/
theorem layerWeight_comm {n : ℕ} (L : ι → Set V) (s t : Fin n → V) (j : ι) :
    layerWeight L t s j = layerWeight L s t j := by
  classical
  rw [layerWeight_def, layerWeight_def]
  congr 1
  ext i
  simp [or_comm]

/-- Invariance of `layerWeight` under permuting the endpoint indices. -/
theorem layerWeight_comp_equiv {n : ℕ} (L : ι → Set V) (s t : Fin n → V)
    (e : Equiv.Perm (Fin n)) (j : ι) :
    layerWeight L (s ∘ e) (t ∘ e) j = layerWeight L s t j := by
  classical
  rw [layerWeight_def, layerWeight_def]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] using hi

/-- Greedy inductive selection of distinct cross-layer matching pairs `(v i, u i)` for `i ∈ I`
such that `v i ∈ L (hw.layerIndex (s i)) ∩ V₂`,
`u i = hw.layerNeighbor (v i) (hw.layerIndex (t i))`, `v` avoids `Set.range t`,
`u` avoids `Set.range s`, and both `v` and `u` are injective on `I`. -/
theorem exists_cross_layer_matching (hw : IsWeld G L) [Finite V] {V₂ : Set V}
    {n : ℕ} {s t : Fin n → V}
    (I : Finset (Fin n))
    (hdiff : ∀ i ∈ I, hw.layerIndex (s i) ≠ hw.layerIndex (t i))
    (hbound : ∀ i ∈ I, layerWeight L s t (hw.layerIndex (s i)) +
      layerWeight L s t (hw.layerIndex (t i)) ≤
        (L (hw.layerIndex (s i)) ∩ V₂).ncard + 1) :
    ∃ v u : Fin n → V,
      (∀ i ∈ I, v i ∈ L (hw.layerIndex (s i)) ∧ v i ∈ V₂) ∧
      (∀ i ∈ I, u i = hw.layerNeighbor (v i) (hw.layerIndex (t i))) ∧
      (∀ i ∈ I, ∀ r : Fin n, v i ≠ t r) ∧
      (∀ i ∈ I, ∀ r : Fin n, u i ≠ s r) ∧
      Set.InjOn v I ∧ Set.InjOn u I := by
  classical
  suffices hrec : ∀ K : Finset (Fin n), K ⊆ I →
      ∃ v u : Fin n → V,
        (∀ i ∈ K, v i ∈ L (hw.layerIndex (s i)) ∧ v i ∈ V₂) ∧
        (∀ i ∈ K, u i = hw.layerNeighbor (v i) (hw.layerIndex (t i))) ∧
        (∀ i ∈ K, ∀ r : Fin n, v i ≠ t r) ∧
        (∀ i ∈ K, ∀ r : Fin n, u i ≠ s r) ∧
        Set.InjOn v K ∧ Set.InjOn u K by
    exact hrec I (Finset.Subset.refl I)
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨s, t, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | @insert i K hiK ih =>
    intro hsub
    have hK_sub : K ⊆ I := Finset.Subset.trans (Finset.subset_insert i K) hsub
    have hiI : i ∈ I := hsub (Finset.mem_insert_self i K)
    obtain ⟨v₀, u₀, hv₀, hu₀, hvt₀, hus₀, hvinj₀, huinj₀⟩ := ih hK_sub
    let j := hw.layerIndex (s i)
    let j' := hw.layerIndex (t i)
    have hjj' : j ≠ j' := hdiff i hiI
    let Sj := Finset.univ.filter fun r : Fin n ↦ s r ∈ L j
    let Tj := Finset.univ.filter fun r : Fin n ↦ t r ∈ L j
    let Sj' := Finset.univ.filter fun r : Fin n ↦ s r ∈ L j'
    let Tj' := Finset.univ.filter fun r : Fin n ↦ t r ∈ L j'
    let F₁ : Finset V := Tj.image t
    let F₂ : Finset V := (K.filter fun r ↦ s r ∈ L j).image v₀
    let F₃ : Finset V := Sj'.image fun r ↦ hw.layerNeighbor (s r) j
    let F₄ : Finset V := (K.filter fun r ↦ t r ∈ L j').image fun r ↦ hw.layerNeighbor (u₀ r) j
    let F : Finset V := F₁ ∪ (F₂ ∪ (F₃ ∪ F₄))
    have hc₁ : F₁.card ≤ Tj.card := Finset.card_image_le
    have hc₂ : F₂.card + 1 ≤ (Sj \ Tj).card := by
      have hsub_s : K.filter (fun r ↦ s r ∈ L j) ⊆ (Sj \ Tj).erase i := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        refine ⟨fun hEq ↦ hiK (hEq ▸ hr.1), ⟨Finset.mem_univ r, hr.2⟩, fun htr ↦ ?_⟩
        exact hdiff r (hK_sub hr.1)
          ((hw.layerIndex_eq_iff.mpr hr.2).trans (hw.layerIndex_eq_iff.mpr htr.2).symm)
      have hiSj : i ∈ Sj \ Tj := by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ i, hw.mem_layerIndex (s i)⟩,
          fun hti ↦ hjj' (hw.layerIndex_eq_iff.mpr hti.2).symm⟩
      calc
        F₂.card + 1 ≤ (K.filter fun r ↦ s r ∈ L j).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ ((Sj \ Tj).erase i).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub_s) 1
        _ = (Sj \ Tj).card := Finset.card_erase_add_one hiSj
    have hc₃ : F₃.card ≤ Sj'.card := Finset.card_image_le
    have hc₄ : F₄.card + 1 ≤ (Tj' \ Sj').card := by
      have hsub_t : K.filter (fun r ↦ t r ∈ L j') ⊆ (Tj' \ Sj').erase i := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        refine ⟨fun hEq ↦ hiK (hEq ▸ hr.1), ⟨Finset.mem_univ r, hr.2⟩, fun hsr ↦ ?_⟩
        exact hdiff r (hK_sub hr.1)
          ((hw.layerIndex_eq_iff.mpr hsr.2).trans (hw.layerIndex_eq_iff.mpr hr.2).symm)
      have hiTj' : i ∈ Tj' \ Sj' := by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ i, hw.mem_layerIndex (t i)⟩,
          fun hsi ↦ hjj' (hw.layerIndex_eq_iff.mpr hsi.2)⟩
      calc
        F₄.card + 1 ≤ (K.filter fun r ↦ t r ∈ L j').card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ ((Tj' \ Sj').erase i).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub_t) 1
        _ = (Tj' \ Sj').card := Finset.card_erase_add_one hiTj'
    have hw_j : (Sj \ Tj).card + Tj.card = layerWeight L s t j := by
      have hunion_eq : (Sj \ Tj) ∪ Tj =
          Finset.univ.filter (fun r : Fin n ↦ s r ∈ L j ∨ t r ∈ L j) := by
        ext r; simp [Sj, Tj]
      dsimp [layerWeight]
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hunion_eq]
    have hw_j' : Sj'.card + (Tj' \ Sj').card = layerWeight L s t j' := by
      have hunion_eq : Sj' ∪ (Tj' \ Sj') =
          Finset.univ.filter (fun r : Fin n ↦ s r ∈ L j' ∨ t r ∈ L j') := by
        ext r; simp [Sj', Tj']
      dsimp [layerWeight]
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm, hunion_eq]
    have hF_lt : (F : Set V).ncard < (L j ∩ V₂).ncard := by
      rw [Set.ncard_coe_finset]
      have hF_le : F.card ≤ F₁.card + F₂.card + F₃.card + F₄.card := by
        have h1 : F.card ≤ F₁.card + (F₂ ∪ (F₃ ∪ F₄)).card :=
          Finset.card_union_le F₁ (F₂ ∪ (F₃ ∪ F₄))
        have h2 := Finset.card_union_le F₂ (F₃ ∪ F₄)
        have h3 := Finset.card_union_le F₃ F₄
        omega
      have hb : layerWeight L s t j + layerWeight L s t j' ≤ (L j ∩ V₂).ncard + 1 := hbound i hiI
      omega
    obtain ⟨vi, hvi_mem, hvi_notF⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard hF_lt
    have hvi_not : vi ∉ F := by simpa using hvi_notF
    let ui : V := hw.layerNeighbor vi j'
    have hui_mem : ui ∈ L j' := hw.layerNeighbor_mem vi j'
    let v : Fin n → V := Function.update v₀ i vi
    let u : Fin n → V := Function.update u₀ i ui
    have hvi_not_t : ∀ r : Fin n, vi ≠ t r := by
      intro r hEq
      by_cases htr : t r ∈ L j
      · apply hvi_not
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, htr⟩, hEq.symm⟩)
      · exact htr (hEq ▸ hvi_mem.1)
    have hui_not_s : ∀ r : Fin n, ui ≠ s r := by
      intro r hEq
      by_cases hsr : s r ∈ L j'
      · apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsr⟩, ?_⟩
        have hback := congrArg (fun x ↦ hw.layerNeighbor x j) hEq
        dsimp only [ui] at hback
        rw [hw.layerNeighbor_layerNeighbor_of_mem j' hvi_mem.1] at hback
        exact hback.symm
      · exact hsr (hEq ▸ hui_mem)
    refine ⟨v, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrK
      · simpa [v] using hvi_mem
      · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
        simpa [v, hne] using hv₀ r hrK
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrK
      · simp [u, v, ui, j']
      · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
        simpa [u, v, hne] using hu₀ r hrK
    · intro r hr q
      rcases Finset.mem_insert.mp hr with rfl | hrK
      · simpa [v] using hvi_not_t q
      · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
        simpa [v, hne] using hvt₀ r hrK q
    · intro r hr q
      rcases Finset.mem_insert.mp hr with rfl | hrK
      · simpa [u] using hui_not_s q
      · have hne : r ≠ i := fun hEq ↦ hiK (hEq ▸ hrK)
        simpa [u, hne] using hus₀ r hrK q
    · intro r₁ hr₁ r₂ hr₂ hEq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₁) with hr₁_eq | hr₁K <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₂) with hr₂_eq | hr₂K
      · exact hr₁_eq.trans hr₂_eq.symm
      · have hne : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
        rw [hr₁_eq] at hEq
        simp only [v, Function.update_self, Function.update_of_ne hne] at hEq
        exfalso; apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        have hs₂_mem : s r₂ ∈ L j := by
          have hv₂_L : v₀ r₂ ∈ L j := hEq ▸ hvi_mem.1
          have hidx := hw.mem_inj hv₂_L (hv₀ r₂ hr₂K).1
          exact hw.layerIndex_eq_iff.mp hidx.symm
        exact Finset.mem_image.mpr ⟨r₂, Finset.mem_filter.mpr ⟨hr₂K, hs₂_mem⟩, hEq.symm⟩
      · have hne : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
        rw [hr₂_eq] at hEq
        simp only [v, Function.update_self, Function.update_of_ne hne] at hEq
        exfalso; apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        have hs₁_mem : s r₁ ∈ L j := by
          have hv₁_L : v₀ r₁ ∈ L j := hEq.symm ▸ hvi_mem.1
          have hidx := hw.mem_inj hv₁_L (hv₀ r₁ hr₁K).1
          exact hw.layerIndex_eq_iff.mp hidx.symm
        exact Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨hr₁K, hs₁_mem⟩, hEq⟩
      · have hne₁ : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
        have hne₂ : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
        simp only [v, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hEq
        exact hvinj₀ hr₁K hr₂K hEq
    · intro r₁ hr₁ r₂ hr₂ hEq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₁) with hr₁_eq | hr₁K <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr₂) with hr₂_eq | hr₂K
      · exact hr₁_eq.trans hr₂_eq.symm
      · have hne : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
        rw [hr₁_eq] at hEq
        simp only [u, Function.update_self, Function.update_of_ne hne] at hEq
        exfalso; apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        have hu₂_mem : u₀ r₂ ∈ L j' := hEq ▸ hui_mem
        have ht₂_mem : t r₂ ∈ L j' := by
          rw [hu₀ r₂ hr₂K] at hu₂_mem
          have hidx := hw.mem_inj hu₂_mem (hw.layerNeighbor_mem _ _)
          exact hw.layerIndex_eq_iff.mp hidx.symm
        refine Finset.mem_image.mpr ⟨r₂, Finset.mem_filter.mpr ⟨hr₂K, ht₂_mem⟩, ?_⟩
        have hback := congrArg (fun x ↦ hw.layerNeighbor x j) hEq
        dsimp only [ui] at hback
        rw [hw.layerNeighbor_layerNeighbor_of_mem j' hvi_mem.1] at hback
        exact hback.symm
      · have hne : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
        rw [hr₂_eq] at hEq
        simp only [u, Function.update_self, Function.update_of_ne hne] at hEq
        exfalso; apply hvi_not
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        have hu₁_mem : u₀ r₁ ∈ L j' := hEq.symm ▸ hui_mem
        have ht₁_mem : t r₁ ∈ L j' := by
          rw [hu₀ r₁ hr₁K] at hu₁_mem
          have hidx := hw.mem_inj hu₁_mem (hw.layerNeighbor_mem _ _)
          exact hw.layerIndex_eq_iff.mp hidx.symm
        refine Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨hr₁K, ht₁_mem⟩, ?_⟩
        have hback := congrArg (fun x ↦ hw.layerNeighbor x j) hEq.symm
        dsimp only [ui] at hback
        rw [hw.layerNeighbor_layerNeighbor_of_mem j' hvi_mem.1] at hback
        exact hback.symm
      · have hne₁ : r₁ ≠ i := fun h ↦ hiK (h ▸ hr₁K)
        have hne₂ : r₂ ≠ i := fun h ↦ hiK (h ▸ hr₂K)
        simp only [u, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hEq
        exact huinj₀ hr₁K hr₂K hEq

end CrossLayerMatching

end Papers.arxiv_2402_11381
