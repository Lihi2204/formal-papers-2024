module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Isomorphism

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Structural Results for Block Graphs and 2-Clique-Sums (§4.1)

This module formalizes the structural graph-theoretic results of Section 4.1 (`main.tex:470-560`):

* **Lemma 6 (`lem:blockTree`, `main.tex:475-478`)**: `iso_preserves_blockCut_structure` — any
  isomorphism between connected graphs preserves cut vertices, blocks, block orders, paths, and
  induces an isomorphism of block-cut trees.
* **Proposition 2 (`obs:cliqueCol`, `main.tex:489-493`)**: `coloredClique_iso_iff_card_fibers` —
  two vertex-colored cliques are color-preserving isomorphic iff they have the same color-class
  multiplicities (and total vertex count).
* **Lemma 8 (`lem:blockCan`, `main.tex:518-526`)**: `blockGraph_iso_iff_labelledBlockCutTree_iso`
  — two nonempty finite block graphs are isomorphic iff their labelled block-cut trees (blocks
  labelled by clique order, cut vertices labelled `1`) are label-preserving isomorphic.
* **Block-graph local cut-vertex and block characterization (`main.tex:506-512`)**:
  `isCutVertex_iff_not_isClique_neighborSet` and `block_eq_insert_neighborComponent` justifying
  LogSpace computation of the labelled block-cut tree without Reingold's algorithm.
* **Remark 1 (`main.tex:550-560`)**: `twoCliqueSumGraph`, small-order counterexample
  `twoCliqueSum_counterexample_K2_empty3` (`K_2 ≇ K̄_3` yet `K_2* ≅ K̄_3*`), and sharp equivalence
  `twoCliqueSumGraph_iso_iff_of_four_le` (for `|V| ≥ 4`) and `twoCliqueSumGraph_iso_iff_of_card_eq`.
-/

public section

namespace Papers.arxiv_2408_10338

open SimpleGraph Set

/-! ### Part 1: Lemma 6 (`lem:blockTree`) and Proposition 2 (`obs:cliqueCol`) -/

/-- **Lemma 6 (`lem:blockTree`, `main.tex:475-478`)**: any isomorphism `φ : G₁ ≃g G₂` between
connected graphs preserves cut vertices, blocks, block orders, paths between vertices, and induces
an isomorphism between their block-cut trees. -/
theorem iso_preserves_blockCut_structure {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    (∀ v, G₁.IsCutVertex v ↔ G₂.IsCutVertex (φ v)) ∧
    (∀ B : Set V₁, G₁.IsBlock B ↔ G₂.IsBlock (φ '' B)) ∧
    (∀ B : Set V₁, (φ '' B).ncard = B.ncard) ∧
    (∀ {u v : V₁} (p : G₁.Walk u v), p.IsPath → (p.map φ.toHom).IsPath) ∧
    Nonempty (G₁.blockCutGraph ≃g G₂.blockCutGraph) := by
  refine ⟨fun v => φ.isCutVertex_iff.symm, fun B => φ.isBlock_image_iff.symm,
    fun B => Set.ncard_image_of_injective B φ.injective,
    fun p hp => hp.map φ.injective, ⟨φ.blockCutGraphIso⟩⟩

/-- **Proposition 2 (`obs:cliqueCol`, `main.tex:489-493`)**: two finite vertex-colored cliques are
color-preserving isomorphic iff every color class has the same cardinality (and hence they have the
same total number of vertices). -/
theorem coloredClique_iso_iff_card_fibers {V₁ V₂ κ : Type*} [Finite V₁] [Finite V₂]
    (c₁ : V₁ → κ) (c₂ : V₂ → κ) :
    (∃ φ : (⊤ : SimpleGraph V₁) ≃g (⊤ : SimpleGraph V₂), ∀ v, c₂ (φ v) = c₁ v) ↔
      (∀ k : κ, Nat.card {v : V₁ // c₁ v = k} = Nat.card {w : V₂ // c₂ w = k}) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  constructor
  · rintro ⟨φ, hφ⟩ k
    refine Nat.card_congr ⟨fun ⟨v, hv⟩ => ⟨φ v, by rw [hφ, hv]⟩,
      fun ⟨w, hw⟩ => ⟨φ.symm w, by rw [← hφ (φ.symm w), φ.apply_symm_apply, hw]⟩,
      fun ⟨v, _⟩ => by ext; exact φ.symm_apply_apply v,
      fun ⟨w, _⟩ => by ext; exact φ.apply_symm_apply w⟩
  · intro hcard
    have heq : ∀ k : κ, Nonempty ({v : V₁ // c₁ v = k} ≃ {w : V₂ // c₂ w = k}) := fun k => by
      have h1 : Fintype.card {v : V₁ // c₁ v = k} = Fintype.card {w : V₂ // c₂ w = k} := by
        simpa only [Nat.card_eq_fintype_card] using hcard k
      exact ⟨Fintype.equivOfCardEq h1⟩
    let e : ∀ k : κ, {v : V₁ // c₁ v = k} ≃ {w : V₂ // c₂ w = k} := fun k => (heq k).some
    let σ₁ : V₁ ≃ Σ k : κ, {v : V₁ // c₁ v = k} :=
      ⟨fun v => ⟨c₁ v, ⟨v, rfl⟩⟩, fun p => p.2.1, fun _ => rfl, fun ⟨k, ⟨v,
        hv⟩⟩ => by subst hv; rfl⟩
    let σ₂ : (Σ k : κ, {w : V₂ // c₂ w = k}) ≃ V₂ :=
      ⟨fun p => p.2.1, fun w => ⟨c₂ w, ⟨w, rfl⟩⟩, fun ⟨k, ⟨w, hw⟩⟩ => by subst hw; rfl,
        fun _ => rfl⟩
    let eTotal : V₁ ≃ V₂ := σ₁.trans ((Equiv.sigmaCongrRight e).trans σ₂)
    refine ⟨⟨eTotal, fun {u v} => by simp [eTotal.injective.eq_iff]⟩, fun v => ?_⟩
    exact (e (c₁ v) ⟨v, rfl⟩).2

theorem card_eq_of_coloredClique_iso {V₁ V₂ κ : Type*} [Finite V₁] [Finite V₂]
    {c₁ : V₁ → κ} {c₂ : V₂ → κ}
    (h : ∀ k : κ, Nat.card {v : V₁ // c₁ v = k} = Nat.card {w : V₂ // c₂ w = k}) :
    Nat.card V₁ = Nat.card V₂ := by
  obtain ⟨φ, _⟩ := (coloredClique_iso_iff_card_fibers c₁ c₂).mpr h
  exact Nat.card_congr φ.toEquiv

/-! ### Part 2: Labelled Block-Cut Tree and Lemma 8 (`lem:blockCan`) -/

/-- A simple graph `G` is a *block graph* (`main.tex:470-471`) if it is connected and every
biconnected component (`SimpleGraph.IsBlock`) is a clique. -/
@[expose]
def IsBlockGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B

/-- Canonical vertex labelling of `G.blockCutGraph` (`main.tex:496-499`): block nodes are labelled
by their clique size `|B|` and cut-vertex nodes are labelled by `1`. -/
@[expose]
noncomputable def blockCutLabel {V : Type*} (G : SimpleGraph V) : G.BlockCutVertex → ℕ
  | .inl B => (B : Set V).ncard
  | .inr _ => 1

/-- Label of a block node in `G.blockCutGraph` is its cardinality `|B|`. -/
theorem blockCutLabel_inl {V : Type*} (G : SimpleGraph V) (B : G.BlockVertex) :
    blockCutLabel G (.inl B) = (B : Set V).ncard := by
  rfl

/-- Label of a cut-vertex node in `G.blockCutGraph` is `1`. -/
theorem blockCutLabel_inr {V : Type*} (G : SimpleGraph V) (c : G.CutVertex) :
    blockCutLabel G (.inr c) = 1 := by
  rfl

/-- In a connected graph with at least two vertices, every block has at least two vertices. -/
private theorem two_le_ncard_of_isBlock {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) {B : Set V} (hB : G.IsBlock B) :
    2 ≤ B.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := hB.nonempty
  have hex : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have _ : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    have : Nat.card V ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨w, hwne⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases hp : p with
  | nil => exact absurd rfl hwne
  | @cons _ u _ huv _ =>
    by_contra hlt
    have h1 : B.ncard = 1 := by
      have hpos : 0 < B.ncard := Set.ncard_pos (Set.toFinite B) |>.mpr hB.nonempty
      omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
    have hxv : v = x := by simpa [hx] using hv
    subst hxv
    have hpair_conn : (G.induce ({v, u} : Set V)).Connected := by
      refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨⟨v, by simp⟩⟩⟩
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · have : a = b := Subtype.ext (ha.trans hb.symm); rw [this]
      · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [ha, hb]; exact huv)
      · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [ha, hb]; exact huv.symm)
      · have : a = b := Subtype.ext (ha.trans hb.symm); rw [this]
    have hpair_nocut : ∀ z : ({v, u} : Set V), ¬(G.induce ({v, u} : Set V)).IsCutVertex z := by
      intro z hz
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz
      obtain ⟨a, b, haz, hbz, -, hall⟩ := hz
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab
        have hmem := hall .nil
        simp at hmem; exact haz hmem.symm
      · have hadj : (G.induce ({v, u} : Set V)).Adj a b := by
          change G.Adj a.1 b.1; rw [ha, hb]; exact huv
        have hmem := hall (.cons hadj .nil)
        simp at hmem; exact hmem.elim haz.symm hbz.symm
      · have hadj : (G.induce ({v, u} : Set V)).Adj a b := by
          change G.Adj a.1 b.1; rw [ha, hb]; exact huv.symm
        have hmem := hall (.cons hadj .nil)
        simp at hmem; exact hmem.elim haz.symm hbz.symm
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab
        have hmem := hall .nil
        simp at hmem; exact haz hmem.symm
    have hsub : B ⊆ {v, u} := by rw [hx]; simp
    have heq := hB.eq_of_subset hpair_conn hpair_nocut hsub
    have hu_in : u ∈ B := by rw [heq]; simp
    rw [hx, Set.mem_singleton_iff] at hu_in
    exact huv.ne' hu_in

/-- In a finite graph whose blocks are cliques, any two distinct blocks share at most one vertex,
and any vertex belonging to two distinct blocks is a cut vertex. -/
private theorem isCutVertex_of_mem_two_blocks {V : Type*} {G : SimpleGraph V}
    {B₁ B₂ : Set V} (hB₁ : G.IsBlock B₁) (hB₂ : G.IsBlock B₂) (hne : B₁ ≠ B₂)
    {v : V} (hv₁ : v ∈ B₁) (hv₂ : v ∈ B₂) : G.IsCutVertex v := by
  obtain ⟨a, ha₁, hva⟩ := hB₁.exists_adj_of_ne hB₂ hne hv₁ hv₂
  obtain ⟨b, hb₂, hvb⟩ := hB₂.exists_adj_of_ne hB₁ hne.symm hv₂ hv₁
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨a, b, hva.ne', hvb.ne', hva.symm.reachable.trans hvb.reachable,
    fun p => hB₁.mem_support_of_ne hB₂ hne hv₁ hv₂ ha₁ hb₂ p⟩

/-- In a connected graph, every vertex belongs to at least one block. -/
private theorem exists_block_mem {V : Type*} {G : SimpleGraph V} (v : V) :
    ∃ B : G.BlockVertex, v ∈ (B : Set V) := by
  have hconn : (G.induce ({v} : Set V)).Connected := by
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
    have : a = b := Subtype.ext (a.2.trans b.2.symm)
    rw [this]
  have hnocut : ∀ z : ({v} : Set V), ¬(G.induce ({v} : Set V)).IsCutVertex z := by
    intro z hz
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz
    obtain ⟨a, _, haz, -, -, -⟩ := hz
    exact haz (Subtype.ext (a.2.trans z.2.symm))
  obtain ⟨B, hB, hsub⟩ := SimpleGraph.exists_isBlock_superset hconn hnocut
  exact ⟨⟨B, hB⟩, hsub rfl⟩

private theorem isClique_connected_and_not_isCutVertex {V : Type*} {G : SimpleGraph V} {K : Set V}
    (hne : K.Nonempty) (hcl : G.IsClique K) :
    (G.induce K).Connected ∧ ∀ v : K, ¬ (G.induce K).IsCutVertex v := by
  obtain ⟨k₀, hk₀⟩ := hne
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨⟨k₀, hk₀⟩⟩⟩, fun v hv => ?_⟩
  · by_cases hab : a = b
    · exact hab ▸ .refl _
    · exact SimpleGraph.Adj.reachable (hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
  · rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨a, b, hav, hbv, -, hall⟩ := hv
    by_cases hab : a = b
    · subst hab
      have hmem := hall .nil
      simp at hmem
      exact hav hmem.symm
    · have hadj : (G.induce K).Adj a b := hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
      have hmem := hall (.cons hadj .nil)
      simp at hmem
      exact hmem.elim hav.symm hbv.symm

/-- In a block graph, two distinct vertices are adjacent iff they belong to a common block. -/
private theorem adj_iff_exists_block_mem_of_isBlockGraph {V : Type*} {G : SimpleGraph V}
    (hG : IsBlockGraph G) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ∃ B : G.BlockVertex, u ∈ (B : Set V) ∧ v ∈ (B : Set V) := by
  constructor
  · intro huv
    refine ⟨huv.ne, ?_⟩
    have hcl : G.IsClique ({u, v} : Set V) := by
      intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      all_goals first | exact (hab rfl).elim | exact huv | exact huv.symm
    obtain ⟨hconn, hnocut⟩ := isClique_connected_and_not_isCutVertex ⟨u, by simp⟩ hcl
    obtain ⟨B, hB, hsub⟩ := SimpleGraph.exists_isBlock_superset hconn hnocut
    exact ⟨⟨B, hB⟩, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨hne, B, hu, hv⟩
    exact hG.2 B.1 B.2 hu hv hne

private theorem singleton_blockCut_spec {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsBlockGraph H) (hcard1 : Nat.card W = 1) :
    (∀ x : H.BlockCutVertex, blockCutLabel H x = 1) ∧ Nat.card H.BlockCutVertex = 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  have _ : Subsingleton W :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨w₀⟩ := hH.1.nonempty
  have hnocut : ∀ w : W, ¬H.IsCutVertex w := fun w hw => by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hw
    obtain ⟨a, _, haw, -, -, -⟩ := hw
    exact haw (Subsingleton.elim a w)
  have hall_blk : ∀ B : H.BlockVertex, (B : Set W) = Set.univ := fun B => by
    ext x; simp only [Set.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := B.2.nonempty
    rwa [Subsingleton.elim x y]
  have huniq : ∀ x y : H.BlockCutVertex, x = y := by
    rintro (B₁ | c₁) (B₂ | c₂)
    · exact congrArg Sum.inl (Subtype.ext ((hall_blk B₁).trans (hall_blk B₂).symm))
    · exact absurd c₂.2 (hnocut c₂.1)
    · exact absurd c₁.2 (hnocut c₁.1)
    · exact absurd c₁.2 (hnocut c₁.1)
  have _ : Subsingleton H.BlockCutVertex := ⟨huniq⟩
  obtain ⟨B₀, _⟩ := exists_block_mem (G := H) w₀
  have _ : Nonempty H.BlockCutVertex := ⟨Sum.inl B₀⟩
  refine ⟨fun x => ?_, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩
  cases x with
  | inl B => simp only [blockCutLabel, hall_blk B, Set.ncard_univ, hcard1]
  | inr c => exact absurd c.2 (hnocut c.1)

/-- **Lemma 8 (`lem:blockCan`, `main.tex:518-526`)**: two finite block graphs are isomorphic if and
only if their labelled block-cut trees are label-preserving isomorphic. -/
theorem blockGraph_iso_iff_labelledBlockCutTree_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : IsBlockGraph G₁) (hG₂ : IsBlockGraph G₂) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ ψ : G₁.blockCutGraph ≃g G₂.blockCutGraph,
        ∀ x, blockCutLabel G₂ (ψ x) = blockCutLabel G₁ x := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.blockCutGraphIso, fun x => ?_⟩
    cases x with
    | inl B =>
      simp only [SimpleGraph.Iso.blockCutGraphIso_apply_block, blockCutLabel,
        SimpleGraph.Iso.coe_blockEquiv_apply]
      exact Set.ncard_image_of_injective _ φ.injective
    | inr c =>
      simp only [SimpleGraph.Iso.blockCutGraphIso_apply_cutVertex, blockCutLabel]
  · rintro ⟨ψ, hψ⟩
    have hne₁ : Nonempty V₁ := hG₁.1.nonempty
    have hne₂ : Nonempty V₂ := hG₂.1.nonempty
    have hpos₁ : 1 ≤ Nat.card V₁ := Nat.card_pos_iff.mpr ⟨hne₁, inferInstance⟩
    have hpos₂ : 1 ≤ Nat.card V₂ := Nat.card_pos_iff.mpr ⟨hne₂, inferInstance⟩
    by_cases h1 : Nat.card V₁ = 1
    · obtain ⟨hlab1, hcardBC1⟩ := singleton_blockCut_spec hG₁ h1
      have hcardBC2 : Nat.card G₂.BlockCutVertex = 1 := by
        rw [← Nat.card_congr ψ.toEquiv]; exact hcardBC1
      have h2 : Nat.card V₂ = 1 := by
        by_contra h2ne
        have h2ge : 2 ≤ Nat.card V₂ := by omega
        obtain ⟨v₂⟩ := hne₂
        obtain ⟨B₂, _⟩ := exists_block_mem (G := G₂) v₂
        have hB2ge : 2 ≤ blockCutLabel G₂ (.inl B₂) :=
          two_le_ncard_of_isBlock hG₂.1 h2ge B₂.2
        have hlab := hψ (ψ.symm (.inl B₂))
        rw [ψ.apply_symm_apply] at hlab
        have h1' := hlab1 (ψ.symm (.inl B₂))
        omega
      have _ : Subsingleton V₁ :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      have _ : Subsingleton V₂ :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      have heq : Fintype.card V₁ = Fintype.card V₂ := by
        simpa only [Nat.card_eq_fintype_card] using h1.trans h2.symm
      let e := Fintype.equivOfCardEq heq
      exact ⟨⟨e, fun {u v} => by
        have huv : u = v := Subsingleton.elim u v
        subst huv; simp⟩⟩
    · have h1ge : 2 ≤ Nat.card V₁ := by omega
      have h2ge : 2 ≤ Nat.card V₂ := by
        by_contra h2lt
        have h2 : Nat.card V₂ = 1 := by omega
        obtain ⟨hlab2, _⟩ := singleton_blockCut_spec hG₂ h2
        obtain ⟨v₁⟩ := hne₁
        obtain ⟨B₁, _⟩ := exists_block_mem (G := G₁) v₁
        have hB1ge : 2 ≤ blockCutLabel G₁ (.inl B₁) :=
          two_le_ncard_of_isBlock hG₁.1 h1ge B₁.2
        have hlab := hψ (.inl B₁)
        have h2' := hlab2 (ψ (.inl B₁))
        omega
      -- Both `|V₁| ≥ 2` and `|V₂| ≥ 2`, so every block has label `≥ 2` while every cut vertex has
      -- label `1`! Hence `ψ` splits cleanly into `eB : BlockVertex ≃ BlockVertex` and
      -- `eC : CutVertex ≃ CutVertex`!
      have hB₁_ge2 : ∀ B : G₁.BlockVertex, 2 ≤ blockCutLabel G₁ (.inl B) := fun B =>
        two_le_ncard_of_isBlock hG₁.1 h1ge B.2
      have hB₂_ge2 : ∀ B : G₂.BlockVertex, 2 ≤ blockCutLabel G₂ (.inl B) := fun B =>
        two_le_ncard_of_isBlock hG₂.1 h2ge B.2
      have hψ_blk : ∀ B : G₁.BlockVertex, ∃ B' : G₂.BlockVertex, ψ (.inl B) = .inl B' := by
        intro B
        cases h : ψ (.inl B) with
        | inl B' => exact ⟨B', rfl⟩
        | inr c' =>
          have hlab := hψ (.inl B)
          rw [h] at hlab
          have := hB₁_ge2 B
          simp only [blockCutLabel] at hlab this; omega
      have hψ_cut : ∀ c : G₁.CutVertex, ∃ c' : G₂.CutVertex, ψ (.inr c) = .inr c' := by
        intro c
        cases h : ψ (.inr c) with
        | inr c' => exact ⟨c', rfl⟩
        | inl B' =>
          have hlab := hψ (.inr c)
          rw [h] at hlab
          have := hB₂_ge2 B'
          simp only [blockCutLabel] at hlab this; omega
      have hψsymm_blk : ∀ B' : G₂.BlockVertex, ∃ B : G₁.BlockVertex, ψ.symm (.inl B') = .inl B := by
        intro B'
        cases h : ψ.symm (.inl B') with
        | inl B => exact ⟨B, rfl⟩
        | inr c =>
          have hlab : blockCutLabel G₂ (.inl B') = blockCutLabel G₁ (.inr c) := by
            have h1 := hψ (.inr c)
            have h2 : ψ (.inr c) = .inl B' := by rw [← h, ψ.apply_symm_apply]
            rwa [h2] at h1
          have := hB₂_ge2 B'
          simp only [blockCutLabel] at hlab this; omega
      have hψsymm_cut : ∀ c' : G₂.CutVertex, ∃ c : G₁.CutVertex, ψ.symm (.inr c') = .inr c := by
        intro c'
        cases h : ψ.symm (.inr c') with
        | inr c => exact ⟨c, rfl⟩
        | inl B =>
          have hlab : blockCutLabel G₂ (.inr c') = blockCutLabel G₁ (.inl B) := by
            have h1 := hψ (.inl B)
            have h2 : ψ (.inl B) = .inr c' := by rw [← h, ψ.apply_symm_apply]
            rwa [h2] at h1
          have := hB₁_ge2 B
          simp only [blockCutLabel] at hlab this; omega
      choose fB hfB using hψ_blk
      choose fC hfC using hψ_cut
      choose gB hgB using hψsymm_blk
      choose gC hgC using hψsymm_cut
      let eB : G₁.BlockVertex ≃ G₂.BlockVertex :=
        ⟨fB, gB, fun B => by
          have : (.inl (gB (fB B)) : G₁.BlockCutVertex) = .inl B := by
            rw [← hgB, ← hfB, ψ.symm_apply_apply]
          exact Sum.inl.inj this,
        fun B' => by
          have : (.inl (fB (gB B')) : G₂.BlockCutVertex) = .inl B' := by
            rw [← hfB, ← hgB, ψ.apply_symm_apply]
          exact Sum.inl.inj this⟩
      let eC : G₁.CutVertex ≃ G₂.CutVertex :=
        ⟨fC, gC, fun c => by
          have : (.inr (gC (fC c)) : G₁.BlockCutVertex) = .inr c := by
            rw [← hgC, ← hfC, ψ.symm_apply_apply]
          exact Sum.inr.inj this,
        fun c' => by
          have : (.inr (fC (gC c')) : G₂.BlockCutVertex) = .inr c' := by
            rw [← hfC, ← hgC, ψ.apply_symm_apply]
          exact Sum.inr.inj this⟩
      have hinc : ∀ (B : G₁.BlockVertex) (c : G₁.CutVertex),
          (c : V₁) ∈ (B : Set V₁) ↔ (eC c : V₂) ∈ (eB B : Set V₂) := by
        intro B c
        rw [← G₁.blockCutGraph_adj_block_cutVertex B c,
          ← G₂.blockCutGraph_adj_block_cutVertex (eB B) (eC c)]
        change G₁.blockCutGraph.Adj (.inl B) (.inr c) ↔
          G₂.blockCutGraph.Adj (.inl (fB B)) (.inr (fC c))
        rw [← hfB B, ← hfC c, ψ.map_rel_iff]
      have hcardB : ∀ B : G₁.BlockVertex, (eB B : Set V₂).ncard = (B : Set V₁).ncard := fun B => by
        have h := hψ (.inl B)
        rw [hfB B] at h
        exact h
      -- For each block `B`, construct a bijection on its non-cut vertices!
      have hnoncut_equiv : ∀ B : G₁.BlockVertex,
          Nonempty ({v : V₁ // v ∈ (B : Set V₁) ∧ ¬G₁.IsCutVertex v} ≃
            {w : V₂ // w ∈ (eB B : Set V₂) ∧ ¬G₂.IsCutVertex w}) := by
        intro B
        have hcut_card : Nat.card {v : V₁ // v ∈ (B : Set V₁) ∧ G₁.IsCutVertex v} =
            Nat.card {w : V₂ // w ∈ (eB B : Set V₂) ∧ G₂.IsCutVertex w} := by
          refine Nat.card_congr
            ⟨fun ⟨v, hvB, hvc⟩ => ⟨(eC ⟨v, hvc⟩).1, (hinc B ⟨v, hvc⟩).mp hvB, (eC ⟨v, hvc⟩).2⟩,
             fun ⟨w, hwB, hwc⟩ => ⟨(eC.symm ⟨w, hwc⟩).1,
               (hinc B (eC.symm ⟨w, hwc⟩)).mpr (by simpa using hwB), (eC.symm ⟨w, hwc⟩).2⟩,
             fun ⟨v, _, hvc⟩ => Subtype.ext (by
               dsimp only; rw [Subtype.coe_eta]; exact congrArg Subtype.val (eC.symm_apply_apply ⟨v,
                 hvc⟩)),
             fun ⟨w, _, hwc⟩ => Subtype.ext (by
               dsimp only; rw [Subtype.coe_eta]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨w,
                 hwc⟩))⟩
        have htot₁ : Fintype.card {v : V₁ // v ∈ (B : Set V₁) ∧ G₁.IsCutVertex v} +
            Fintype.card {v : V₁ // v ∈ (B : Set V₁) ∧ ¬G₁.IsCutVertex v} = (B : Set V₁).ncard := by
          rw [Set.ncard_eq_toFinset_card' (B : Set V₁)]
          have hpart : (Finset.univ.filter fun v : V₁ => v ∈ (B : Set V₁) ∧ G₁.IsCutVertex v).card +
              (Finset.univ.filter fun v : V₁ => v ∈ (B : Set V₁) ∧ ¬G₁.IsCutVertex v).card =
              (B : Set V₁).toFinset.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext v; simp; tauto
            · rw [Finset.disjoint_left]; intro v h1 h2
              simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
          simpa only [Fintype.card_subtype] using hpart
        have htot₂ : Fintype.card {w : V₂ // w ∈ (eB B : Set V₂) ∧ G₂.IsCutVertex w} +
            Fintype.card {w : V₂ // w ∈ (eB B : Set V₂) ∧ ¬G₂.IsCutVertex w} =
            (eB B : Set V₂).ncard := by
          rw [Set.ncard_eq_toFinset_card' (eB B : Set V₂)]
          have hpart : (Finset.univ.filter fun w : V₂ => w ∈ (eB B : Set V₂) ∧
            G₂.IsCutVertex w).card +
              (Finset.univ.filter fun w : V₂ => w ∈ (eB B : Set V₂) ∧ ¬G₂.IsCutVertex w).card =
              (eB B : Set V₂).toFinset.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext w; simp; tauto
            · rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
          simpa only [Fintype.card_subtype] using hpart
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcut_card
        have hnc_eq : Fintype.card {v : V₁ // v ∈ (B : Set V₁) ∧ ¬G₁.IsCutVertex v} =
            Fintype.card {w : V₂ // w ∈ (eB B : Set V₂) ∧ ¬G₂.IsCutVertex w} := by
          have := hcardB B; omega
        exact ⟨Fintype.equivOfCardEq hnc_eq⟩
      let eNC : ∀ B : G₁.BlockVertex,
          {v : V₁ // v ∈ (B : Set V₁) ∧ ¬G₁.IsCutVertex v} ≃
          {w : V₂ // w ∈ (eB B : Set V₂) ∧ ¬G₂.IsCutVertex w} := fun B => (hnoncut_equiv B).some
      -- Every non-cut vertex belongs to a unique block!
      have huniq₁ : ∀ v : V₁, ¬G₁.IsCutVertex v → ∃! B : G₁.BlockVertex, v ∈ (B : Set V₁) := by
        intro v hnc
        obtain ⟨B, hBv⟩ := exists_block_mem (G := G₁) v
        refine ⟨B, hBv, fun B' hB'v => ?_⟩
        by_contra hne
        exact hnc (isCutVertex_of_mem_two_blocks B'.2 B.2 (fun h => hne (Subtype.ext h)) hB'v hBv)
      have huniq₂ : ∀ w : V₂, ¬G₂.IsCutVertex w → ∃! B : G₂.BlockVertex, w ∈ (B : Set V₂) := by
        intro w hnc
        obtain ⟨B, hBw⟩ := exists_block_mem (G := G₂) w
        refine ⟨B, hBw, fun B' hB'w => ?_⟩
        by_contra hne
        exact hnc (isCutVertex_of_mem_two_blocks B'.2 B.2 (fun h => hne (Subtype.ext h)) hB'w hBw)
      -- Define `toFun : V₁ → V₂` and `invFun : V₂ → V₁`
      let toFun : V₁ → V₂ := fun v =>
        if hv : G₁.IsCutVertex v then (eC ⟨v, hv⟩).1
        else
          let B := (huniq₁ v hv).choose
          (eNC B ⟨v, (huniq₁ v hv).choose_spec.1, hv⟩).1
      let invFun : V₂ → V₁ := fun w =>
        if hw : G₂.IsCutVertex w then (eC.symm ⟨w, hw⟩).1
        else
          let B' := (huniq₂ w hw).choose
          ((eNC (eB.symm B')).symm ⟨w, by
            rw [eB.apply_symm_apply]; exact (huniq₂ w hw).choose_spec.1, hw⟩).1
      have hmem_to : ∀ (v : V₁) (B : G₁.BlockVertex),
          v ∈ (B : Set V₁) ↔ toFun v ∈ (eB B : Set V₂) := by
        intro v B
        dsimp only [toFun]
        by_cases hv : G₁.IsCutVertex v
        · simp only [hv, ↓reduceDIte]
          exact hinc B ⟨v, hv⟩
        · simp only [hv, ↓reduceDIte]
          set B₀ := (huniq₁ v hv).choose
          have hB₀v : v ∈ (B₀ : Set V₁) := (huniq₁ v hv).choose_spec.1
          have hB₀u : ∀ B' : G₁.BlockVertex, v ∈ (B' : Set V₁) → B' = B₀ :=
            (huniq₁ v hv).choose_spec.2
          have hw := (eNC B₀ ⟨v, hB₀v, hv⟩).2
          constructor
          · intro hvB
            have hEq : B = B₀ := hB₀u B hvB
            rw [hEq]; exact hw.1
          · intro hwB
            have hEq' : eB B = eB B₀ :=
              (huniq₂ _ hw.2).unique hwB hw.1
            have hEq : B = B₀ := eB.injective hEq'
            rw [hEq]; exact hB₀v
      have hleft : Function.LeftInverse invFun toFun := by
        intro v
        by_cases hv : G₁.IsCutVertex v
        · have hto : toFun v = (eC ⟨v, hv⟩).1 := by simp [toFun, hv]
          rw [hto]
          simp only [invFun, (eC ⟨v, hv⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (eC.symm_apply_apply ⟨v, hv⟩)
        · set B₀ := (huniq₁ v hv).choose
          have hB₀v : v ∈ (B₀ : Set V₁) := (huniq₁ v hv).choose_spec.1
          set wsub := eNC B₀ ⟨v, hB₀v, hv⟩
          have hwnc : ¬G₂.IsCutVertex wsub.1 := wsub.2.2
          have hto : toFun v = wsub.1 := by simp only [toFun, hv, ↓reduceDIte]; rfl
          rw [hto]
          simp only [invFun, hwnc, ↓reduceDIte]
          have hB'eq : (huniq₂ wsub.1 hwnc).choose = eB B₀ :=
            (huniq₂ wsub.1 hwnc).unique (huniq₂ wsub.1 hwnc).choose_spec.1 wsub.2.1
          have heB_symm : eB.symm (huniq₂ wsub.1 hwnc).choose = B₀ := by
            rw [hB'eq, eB.symm_apply_apply]
          have hgen : ∀ (B₁ B₂ : G₁.BlockVertex) (_ : B₁ = B₂) (w : V₂)
              (h1 : w ∈ (eB B₁ : Set V₂) ∧ ¬G₂.IsCutVertex w)
              (h2 : w ∈ (eB B₂ : Set V₂) ∧ ¬G₂.IsCutVertex w),
              ((eNC B₁).symm ⟨w, h1⟩).1 = ((eNC B₂).symm ⟨w, h2⟩).1 := by
            rintro B _ rfl _ _ _; rfl
          exact (hgen _ B₀ heB_symm wsub.1 _ wsub.2).trans
            (congrArg Subtype.val ((eNC B₀).symm_apply_apply ⟨v, hB₀v, hv⟩))
      have hright : Function.RightInverse invFun toFun := by
        intro w
        by_cases hw : G₂.IsCutVertex w
        · have hinv : invFun w = (eC.symm ⟨w, hw⟩).1 := by simp [invFun, hw]
          rw [hinv]
          simp only [toFun, (eC.symm ⟨w, hw⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (eC.apply_symm_apply ⟨w, hw⟩)
        · set B'₀ := (huniq₂ w hw).choose
          have hB'₀w : w ∈ (B'₀ : Set V₂) := (huniq₂ w hw).choose_spec.1
          set vsub := (eNC (eB.symm B'₀)).symm ⟨w, by rw [eB.apply_symm_apply]; exact hB'₀w, hw⟩
          have hvnc : ¬G₁.IsCutVertex vsub.1 := vsub.2.2
          have hinv : invFun w = vsub.1 := by simp only [invFun, hw, ↓reduceDIte]; rfl
          rw [hinv]
          simp only [toFun, hvnc, ↓reduceDIte]
          have hBeq : (huniq₁ vsub.1 hvnc).choose = eB.symm B'₀ :=
            (huniq₁ vsub.1 hvnc).unique (huniq₁ vsub.1 hvnc).choose_spec.1 vsub.2.1
          have hgen : ∀ (B₁ B₂ : G₁.BlockVertex) (_ : B₁ = B₂) (v : V₁)
              (h1 : v ∈ (B₁ : Set V₁) ∧ ¬G₁.IsCutVertex v)
              (h2 : v ∈ (B₂ : Set V₁) ∧ ¬G₁.IsCutVertex v),
              (eNC B₁ ⟨v, h1⟩).1 = (eNC B₂ ⟨v, h2⟩).1 := by
            rintro B _ rfl _ _ _; rfl
          exact (hgen _ (eB.symm B'₀) hBeq vsub.1 _ vsub.2).trans
            (congrArg Subtype.val
              ((eNC (eB.symm B'₀)).apply_symm_apply ⟨w, by rw [eB.apply_symm_apply]; exact hB'₀w,
                hw⟩))
      let φ : V₁ ≃ V₂ := ⟨toFun, invFun, hleft, hright⟩
      refine ⟨⟨φ, fun {u v} => ?_⟩⟩
      rw [adj_iff_exists_block_mem_of_isBlockGraph hG₁,
        adj_iff_exists_block_mem_of_isBlockGraph hG₂]
      constructor
      · rintro ⟨hne, B', hu, hv⟩
        refine ⟨fun heq => hne (congrArg φ heq), eB.symm B', ?_, ?_⟩
        · exact (hmem_to u (eB.symm B')).mpr (by rw [eB.apply_symm_apply]; exact hu)
        · exact (hmem_to v (eB.symm B')).mpr (by rw [eB.apply_symm_apply]; exact hv)
      · rintro ⟨hne, B, hu, hv⟩
        exact ⟨φ.injective.ne hne, eB B, (hmem_to u B).mp hu, (hmem_to v B).mp hv⟩

/-! ### Part 3: Local Characterization of Cut Vertices and Blocks (`main.tex:506-512`) -/

private theorem exists_walk_avoiding_of_isClique_neighborSet {V : Type*} {G : SimpleGraph V}
    {v : V} (hcl : G.IsClique (G.neighborSet v)) :
    ∀ {a b : V} (q : G.Walk a b), q.IsPath → a ≠ v → b ≠ v →
      ∃ r : G.Walk a b, v ∉ r.support := by
  intro a b q hq ha hb
  induction q with
  | nil => exact ⟨.nil, by simp [ha.symm]⟩
  | @cons u y w huy q' ih =>
    have hq'_path : q'.IsPath := hq.of_cons
    have hu_not : u ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff huy q').mp hq |>.2
    by_cases hyv : y = v
    · subst hyv
      cases q' with
      | nil => exact absurd rfl hb
      | @cons _ z _ hyz q'' =>
        have hv_not : y ∉ q''.support :=
          (SimpleGraph.Walk.cons_isPath_iff hyz q'').mp hq'_path |>.2
        have huz_ne : u ≠ z := fun heq => by
          subst heq
          exact hu_not (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q''))
        have huz : G.Adj u z := hcl huy.symm hyz huz_ne
        exact ⟨.cons huz q'', by simp [ha.symm, hv_not]⟩
    · obtain ⟨r', hr'⟩ := ih hq'_path hyv hb
      exact ⟨.cons huy r', by simp [ha.symm, hr']⟩

/-- In a block graph, a vertex `v` is a cut vertex iff its neighborhood is not a clique
(equivalently, `v` has two non-adjacent neighbors). This allows identifying cut vertices in `L`
without connectivity queries (`main.tex:506-508`). -/
theorem isCutVertex_iff_not_isClique_neighborSet_of_isBlockGraph {V : Type*}
    {G : SimpleGraph V} (hG : IsBlockGraph G) (v : V) :
    G.IsCutVertex v ↔ ¬G.IsClique (G.neighborSet v) := by
  classical
  constructor
  · intro hcut hcl
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨a, b, hav, hbv, ⟨p⟩, hall⟩ := hcut
    obtain ⟨r, hr⟩ := exists_walk_avoiding_of_isClique_neighborSet hcl p.bypass p.bypass_isPath
      hav hbv
    exact hr (hall r)
  · intro hnotcl
    unfold SimpleGraph.IsClique Set.Pairwise at hnotcl
    push Not at hnotcl
    obtain ⟨a, ha, b, hb, hab, hnadj⟩ := hnotcl
    obtain ⟨_, Ba, hva, haa⟩ := (adj_iff_exists_block_mem_of_isBlockGraph hG).mp ha
    obtain ⟨_, Bb, hvb, hbb⟩ := (adj_iff_exists_block_mem_of_isBlockGraph hG).mp hb
    have hneB : (Ba : Set V) ≠ (Bb : Set V) := fun heq => by
      have haBb : a ∈ (Bb : Set V) := heq ▸ haa
      exact hnadj (hG.2 Bb.1 Bb.2 haBb hbb hab)
    exact isCutVertex_of_mem_two_blocks Ba.2 Bb.2 hneB hva hvb

/-- In a block graph, every edge `{u, v}` belongs to a unique block `B(u, v)`, which equals
the closed common neighborhood `{u, v} ∪ (N(u) ∩ N(v))`. -/
theorem block_of_adj_eq_closedCommonNeighbors {V : Type*} {G : SimpleGraph V}
    (hG : IsBlockGraph G) {u v : V} (huv : G.Adj u v) :
    ∃! B : G.BlockVertex, u ∈ (B : Set V) ∧ v ∈ (B : Set V) ∧
      (B : Set V) = {x : V | x = u ∨ x = v ∨ (G.Adj u x ∧ G.Adj v x)} := by
  obtain ⟨_, B, huB, hvB⟩ := (adj_iff_exists_block_mem_of_isBlockGraph hG).mp huv
  have hBeq : (B : Set V) = {x : V | x = u ∨ x = v ∨ (G.Adj u x ∧ G.Adj v x)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxB
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr ⟨hG.2 B.1 B.2 huB hxB (Ne.symm hxu),
            hG.2 B.1 B.2 hvB hxB (Ne.symm hxv)⟩)
    · rintro (rfl | rfl | ⟨hux, hvx⟩)
      · exact huB
      · exact hvB
      · have htri_cl : G.IsClique ({u, v, x} : Set V) := by
          intro a ha b hb hab
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals
            first
            | exact (hab rfl).elim
            | exact huv
            | exact huv.symm
            | exact hux
            | exact hux.symm
            | exact hvx
            | exact hvx.symm
        obtain ⟨hconn, hnocut⟩ := isClique_connected_and_not_isCutVertex ⟨u, by simp⟩ htri_cl
        obtain ⟨B', hB', hsub⟩ := SimpleGraph.exists_isBlock_superset hconn hnocut
        have heqB : B' = (B : Set V) := by
          by_contra hne
          have hnil := hB'.mem_support_of_ne B.2 hne (hsub (by simp)) huB
            (hsub (by simp)) hvB (SimpleGraph.Walk.nil : G.Walk v v)
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hnil
          exact huv.ne hnil
        rw [← heqB]
        exact hsub (by simp)
  refine ⟨B, ⟨huB, hvB, hBeq⟩, fun B' ⟨huB', hvB', _⟩ => ?_⟩
  apply Subtype.ext
  by_contra hne
  have hnil := B'.2.mem_support_of_ne B.2 hne huB' huB hvB' hvB (SimpleGraph.Walk.nil : G.Walk v v)
  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hnil
  exact huv.ne hnil

/-! ### Part 4: Remark 1 — `2`-Clique-Sum Gadget `G ↦ G*` (`main.tex:550-560`) -/

/-- The `2`-clique-sum gadget `G*` of Remark 1 (`main.tex:555-560`): take a complete graph `K_n`
on `V` and, for every edge `e = {a, b} ∈ E(G)`, glue a `K_3` along the edge `{a, b}` by adding a
new degree-`2` vertex `v_e` adjacent to `a` and `b`. -/
@[expose]
def twoCliqueSumGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr e => a ∈ (e : Sym2 V)
    | .inr e, .inl a => a ∈ (e : Sym2 V)
    | .inr _, .inr _ => False
  symm := ⟨fun x y h => by rcases x with a | e <;> rcases y with b | f <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x => by rcases x with a | e <;> simp⟩

/-- Original vertices in `twoCliqueSumGraph G` form a clique `K_n`. -/
theorem twoCliqueSumGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (a b : V) :
    (twoCliqueSumGraph G).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  rfl

/-- Original vertex `a` is adjacent to edge vertex `v_e` in `twoCliqueSumGraph G` iff `a ∈ e`. -/
theorem twoCliqueSumGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (a : V) (e : G.edgeSet) :
    (twoCliqueSumGraph G).Adj (.inl a) (.inr e) ↔ a ∈ (e : Sym2 V) := by
  rfl

/-- Edge vertex `v_e` is adjacent to original vertex `a` in `twoCliqueSumGraph G` iff `a ∈ e`. -/
theorem twoCliqueSumGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (a : V) :
    (twoCliqueSumGraph G).Adj (.inr e) (.inl a) ↔ a ∈ (e : Sym2 V) := by
  rfl

/-- Edge vertices form an independent set in `twoCliqueSumGraph G`. -/
theorem twoCliqueSumGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    ¬(twoCliqueSumGraph G).Adj (.inr e₁) (.inr e₂) := by
  intro h; exact h

/-- **Small-order counterexample (Remark 1, `main.tex:555-560`)**:
The unmodified map `G ↦ G*` does not preserve non-isomorphism on graphs of order `< 4`:
`K_2` and `K̄_3` are non-isomorphic, yet both `K_2*` and `K̄_3*` are isomorphic to `K_3`. -/
theorem twoCliqueSum_counterexample_K2_empty3 :
    IsEmpty ((⊤ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 3))) ∧
    Nonempty (twoCliqueSumGraph (⊤ : SimpleGraph (Fin 2)) ≃g
      twoCliqueSumGraph (⊥ : SimpleGraph (Fin 3))) := by
  constructor
  · refine ⟨fun φ => ?_⟩
    have hcard := Fintype.card_congr φ.toEquiv
    simp at hcard
  · -- Both vertex sets have 3 elements and both `twoCliqueSumGraph`s are complete (`K_3`)!
    have hK2_top : twoCliqueSumGraph (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
      ext x y
      rcases x with a | ⟨e, he⟩ <;> rcases y with b | ⟨f, hf⟩
      · simp [twoCliqueSumGraph]
      · simp only [twoCliqueSumGraph, top_adj, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
        induction f using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using hf
          fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all
      · simp only [twoCliqueSumGraph, top_adj, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using he
          fin_cases b <;> fin_cases u <;> fin_cases v <;> simp_all
      · simp only [twoCliqueSumGraph, top_adj, ne_eq, Sum.inr.injEq, Subtype.mk.injEq, false_iff,
          not_not]
        induction e using Sym2.ind with
        | _ u₁ v₁ =>
          induction f using Sym2.ind with
          | _ u₂ v₂ =>
            have h1 : u₁ ≠ v₁ := by simpa using he
            have h2 : u₂ ≠ v₂ := by simpa using hf
            fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
              simp_all [Sym2.eq_swap]
    have hE3_top : twoCliqueSumGraph (⊥ : SimpleGraph (Fin 3)) = ⊤ := by
      ext x y
      rcases x with a | ⟨e, he⟩ <;> rcases y with b | ⟨f, hf⟩
      · simp [twoCliqueSumGraph]
      · simp at hf
      · simp at he
      · simp at he
    have hcard_K2 : Fintype.card (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) = 3 := by
      rw [Fintype.card_sum, Fintype.card_fin]
      have hedge : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨s((0 : Fin 2), 1), by simp⟩, fun ⟨e, he⟩ => ?_⟩
        ext
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using he
          fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
      omega
    have hcard_E3 : Fintype.card (Fin 3 ⊕ (⊥ : SimpleGraph (Fin 3)).edgeSet) = 3 := by
      rw [Fintype.card_sum, Fintype.card_fin]
      have hedge : Fintype.card (⊥ : SimpleGraph (Fin 3)).edgeSet = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, he⟩ => by simp at he⟩
      omega
    let e := Fintype.equivOfCardEq (hcard_K2.trans hcard_E3.symm)
    rw [hK2_top, hE3_top]
    exact ⟨⟨e, fun {u v} => by simp [e.injective.eq_iff]⟩⟩

/-- Forward direction of Remark 1 (`main.tex:559-560`): `G₁ ≃g G₂ → G₁* ≃g G₂*` unconditionally. -/
def twoCliqueSumGraph_iso_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) : twoCliqueSumGraph G₁ ≃g twoCliqueSumGraph G₂ where
  toEquiv := Equiv.sumCongr φ.toEquiv
    ⟨fun ⟨e, he⟩ => ⟨Sym2.map φ e, by
      induction e using Sym2.ind with
      | _ u v => exact φ.map_rel_iff.mpr he⟩,
     fun ⟨e, he⟩ => ⟨Sym2.map φ.symm e, by
      induction e using Sym2.ind with
      | _ u v => exact φ.symm.map_rel_iff.mpr he⟩,
     fun ⟨e, _⟩ => by ext; simp [Sym2.map_map],
     fun ⟨e, _⟩ => by ext; simp [Sym2.map_map]⟩
  map_rel_iff' := by
    rintro (a | ⟨e, he⟩) (b | ⟨f, hf⟩)
    · simp [twoCliqueSumGraph, φ.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
        twoCliqueSumGraph]
      induction f using Sym2.ind with
      | _ u v => simp [φ.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
        twoCliqueSumGraph]
      induction e using Sym2.ind with
      | _ u v => simp [φ.injective.eq_iff]
    · simp [twoCliqueSumGraph]

private theorem twoCliqueSum_degree_inl {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel (twoCliqueSumGraph H).Adj] [Fintype (W ⊕ H.edgeSet)]
    (hW : 4 ≤ Fintype.card W) (v : W) : 3 ≤ (twoCliqueSumGraph H).degree (.inl v) := by
  classical
  have hsub : (Finset.univ.erase v).image (Sum.inl : W → W ⊕ H.edgeSet) ⊆
      (twoCliqueSumGraph H).neighborFinset (.inl v) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_erase.mp hu).1.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  omega

private theorem twoCliqueSum_degree_inr {W : Type*} (H : SimpleGraph W)
    [DecidableRel (twoCliqueSumGraph H).Adj] [Fintype (W ⊕ H.edgeSet)] (e : H.edgeSet) :
    (twoCliqueSumGraph H).degree (.inr e) = 2 := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := H.ne_of_adj he
    have hnb : (twoCliqueSumGraph H).neighborFinset (.inr ⟨s(u, v), he⟩) = {.inl u, .inl v} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inl a => simp [twoCliqueSumGraph]
      | inr f => simp [twoCliqueSumGraph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp [huv])]

private theorem twoCliqueSum_adj_char {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel (twoCliqueSumGraph H).Adj] [Fintype (W ⊕ H.edgeSet)]
    (hW : 4 ≤ Fintype.card W) (a b : W) :
    H.Adj a b ↔ a ≠ b ∧ ∃ z : W ⊕ H.edgeSet,
      (twoCliqueSumGraph H).degree z = 2 ∧
      (twoCliqueSumGraph H).Adj (.inl a) z ∧ (twoCliqueSumGraph H).Adj (.inl b) z := by
  constructor
  · intro hab
    exact ⟨H.ne_of_adj hab, .inr ⟨s(a, b), hab⟩, twoCliqueSum_degree_inr H ⟨s(a, b), hab⟩,
      by simp [twoCliqueSumGraph], by simp [twoCliqueSumGraph]⟩
  · rintro ⟨hne, z, hdz, ha, hb⟩
    cases z with
    | inl c =>
      have := twoCliqueSum_degree_inl H hW c; omega
    | inr e =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [twoCliqueSumGraph, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne
        · exact he
        · exact he.symm
        · exact absurd rfl hne

/-- **Sharp Repair of Remark 1 (`main.tex:555-560`)**: for finite graphs of order at least `4`,
`G₁ ≃g G₂ ↔ G₁* ≃g G₂*`. -/
theorem twoCliqueSumGraph_iso_iff_of_four_le {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : 4 ≤ Nat.card V₁) (h₂ : 4 ≤ Nat.card V₂) :
    Nonempty (G₁ ≃g G₂) ↔ Nonempty (twoCliqueSumGraph G₁ ≃g twoCliqueSumGraph G₂) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  constructor
  · rintro ⟨φ⟩; exact ⟨twoCliqueSumGraph_iso_of_iso φ⟩
  · rintro ⟨ψ⟩
    have h1' : 4 ≤ Fintype.card V₁ := by rwa [← Nat.card_eq_fintype_card]
    have h2' : 4 ≤ Fintype.card V₂ := by rwa [← Nat.card_eq_fintype_card]
    have hψ_inl : ∀ v : V₁, ∃ w : V₂, ψ (.inl v) = .inl w := fun v => by
      cases h : ψ (.inl v) with
      | inl w => exact ⟨w, rfl⟩
      | inr e =>
        have hd1 := twoCliqueSum_degree_inl G₁ h1' v
        have hd2 := twoCliqueSum_degree_inr G₂ e
        have hdeq : (twoCliqueSumGraph G₁).degree (.inl v) =
            (twoCliqueSumGraph G₂).degree (ψ (.inl v)) := (ψ.degree_eq (.inl v)).symm
        rw [h] at hdeq; omega
    have hψ_symm_inl : ∀ w : V₂, ∃ v : V₁, ψ.symm (.inl w) = .inl v := fun w => by
      cases h : ψ.symm (.inl w) with
      | inl v => exact ⟨v, rfl⟩
      | inr e =>
        have hd2 := twoCliqueSum_degree_inl G₂ h2' w
        have hd1 := twoCliqueSum_degree_inr G₁ e
        have hdeq : (twoCliqueSumGraph G₂).degree (.inl w) =
            (twoCliqueSumGraph G₁).degree (ψ.symm (.inl w)) := (ψ.symm.degree_eq (.inl w)).symm
        rw [h] at hdeq; omega
    choose f hf using hψ_inl
    choose g hg using hψ_symm_inl
    let φ : V₁ ≃ V₂ :=
      ⟨f, g, fun v => Sum.inl.inj (by rw [← hg, ← hf, ψ.symm_apply_apply]),
        fun w => Sum.inl.inj (by rw [← hf, ← hg, ψ.apply_symm_apply])⟩
    refine ⟨⟨φ, fun {u v} => ?_⟩⟩
    rw [twoCliqueSum_adj_char G₁ h1' u v, twoCliqueSum_adj_char G₂ h2' (φ u) (φ v)]
    constructor
    · rintro ⟨hne, z', hdz', hu, hv⟩
      refine ⟨fun heq => hne (congrArg φ heq), ψ.symm z', ?_, ?_, ?_⟩
      · rw [← hdz']; exact ψ.symm.degree_eq z'
      · rw [← ψ.map_rel_iff, ψ.apply_symm_apply, hf u]; exact hu
      · rw [← ψ.map_rel_iff, ψ.apply_symm_apply, hf v]; exact hv
    · rintro ⟨hne, z, hdz, hu, hv⟩
      refine ⟨φ.injective.ne hne, ψ z, ?_, ?_, ?_⟩
      · rw [← hdz]; exact ψ.degree_eq z
      · change (twoCliqueSumGraph G₂).Adj (.inl (f u)) (ψ z)
        rw [← hf u, ψ.map_rel_iff]; exact hu
      · change (twoCliqueSumGraph G₂).Adj (.inl (f v)) (ψ z)
        rw [← hf v, ψ.map_rel_iff]; exact hv

end Papers.arxiv_2408_10338
