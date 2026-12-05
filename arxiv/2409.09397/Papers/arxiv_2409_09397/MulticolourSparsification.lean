module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09397.GraphLemmas
public import Papers.arxiv_2409_09397.DfsEnumeration
public import PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner

import Papers.arxiv_2409_09397.KeySparsification
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Multicolour Sparsification for Monochromatic Induced-Tree-Free Graphs

This module formalizes the multicolour DFS sparse-pair lemma and the vector degree-bound
sparsification step underlying `\label{multicolour}` from Section 4 of Nguyen–Scott–Seymour,
*Trees and near-linear stable sets* (`arXiv:2409.09397`, `paper.tex` lines 860–875).

## Main declarations

- `Papers.arxiv_2409_09397.exists_multicolour_sparse_pair`
- `Papers.arxiv_2409_09397.exists_multicolour_induce_sparse`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Auxiliary Graph, Edge-Labeling, and Sparsity Helpers -/

section AuxHelpers

private abbrev mapVal {V : Type*} {S : Set V} (A : Finset S) : Finset V :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_mapVal {V : Type*} {S : Set V} {A : Finset S} {v : V} :
    v ∈ mapVal A ↔ ∃ u ∈ A, u.1 = v := Finset.mem_map

private lemma mapVal_subset {V : Type*} {F : Finset V} (A : Finset (F : Set V)) :
    mapVal A ⊆ F := fun _ hu ↦ let ⟨w, _, h⟩ := mem_mapVal.mp hu; h ▸ w.2

private lemma isIndepSet_mapVal {V : Type*} {G : SimpleGraph V} {S : Set V} {A : Finset S}
    (hA : (G.induce S).IsIndepSet (A : Set S)) : G.IsIndepSet (mapVal A : Set V) :=
  fun _ ha _ hb hab hadj ↦ by
    obtain ⟨_, ha', h1⟩ := mem_mapVal.mp ha; obtain ⟨_, hb', h2⟩ := mem_mapVal.mp hb
    exact hA ha' hb' (fun h ↦ hab (h1 ▸ h2 ▸ congrArg Subtype.val h)) (by rwa [induce_adj, h1, h2])

private lemma degree_induce_eq_zero_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun w hw ↦
    let h := (mem_neighborFinset _ v w).mp hw; hS v.2 w.2 (fun e ↦ h.ne (Subtype.ext e)) h

private lemma cliqueNum_induce_subset_neighborSet_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {S : Set V} (hS : S ⊆ G.neighborSet v) : (G.induce S).cliqueNum + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  have hv_not : v ∉ mapVal K := fun h ↦
    let ⟨u, _, huv⟩ := mem_mapVal.mp h; G.loopless.irrefl v (huv ▸ hS u.2)
  have hcl : G.IsClique ((insert v (mapVal K) : Finset V) : Set V) := fun _ ha _ hb hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact let ⟨w, _, h⟩ := mem_mapVal.mp hb'; h ▸ hS w.2
    · exact let ⟨u, _, h⟩ := mem_mapVal.mp ha'; h ▸ (hS u.2).symm
    · obtain ⟨_, hu, h1⟩ := mem_mapVal.mp ha'; obtain ⟨_, hw, h2⟩ := mem_mapVal.mp hb'
      have := hK.1 hu hw fun h ↦ hab (h1 ▸ h2 ▸ congrArg Subtype.val h)
      rwa [induce_adj, h1, h2] at this
  exact (by rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hK.2] :
    (insert v (mapVal K)).card = (G.induce S).cliqueNum + 1) ▸ hcl.card_le_cliqueNum

private lemma labelGraph_induce {V κ : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling κ)
    (s : Set V) (γ : κ) : (col.induce s).labelGraph γ = (col.labelGraph γ).induce s := by
  ext u v; simp only [EdgeLabeling.labelGraph_adj, induce_adj, ← EdgeLabeling.get_eq,
    EdgeLabeling.get_induce]

private lemma degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by subst h; congr!

private lemma card_coe_finset {V : Type*} (A : Finset V) : Fintype.card (A : Set V) = A.card :=
  Fintype.card_coe A

private lemma card_neighborFinset_inter_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (B : Finset V) :
    (G.neighborFinset a ∩ B).card = (B.filter (G.Adj a)).card := by
  congr 1; ext w; simp [mem_neighborFinset, and_comm]

private lemma degree_induce_finset_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (a : (A : Set V)) :
    (G.induce (A : Set V)).degree a = (G.neighborFinset a.1 ∩ A).card :=
  (card_neighborFinset_eq_degree ..).symm.trans <| Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset ..).mpr ((mem_neighborFinset _ a w).mp hw), w.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ let ⟨h1, h2⟩ := Finset.mem_inter.mp hw
    ⟨⟨w, h2⟩, (mem_neighborFinset _ a ⟨w, h2⟩).mpr ((mem_neighborFinset G a.1 w).mp h1), rfl⟩

private lemma degree_induce_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : A ⊆ B) (a : (A : Set V)) :
    (G.induce (A : Set V)).degree a ≤ (G.induce (B : Set V)).degree ⟨a.1, hAB a.2⟩ := by
  classical
  simp only [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun w ↦ ⟨w.1, hAB w.2⟩)
    (fun w hw ↦ (mem_neighborFinset ..).mpr ((mem_neighborFinset _ a w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (a : (A : Set V)) : (G.induce (A : Set V)).degree a ≤ G.degree a.1 := by
  classical
  rw [degree_induce_finset_eq_card_inter, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

private lemma degree_induce_mapVal {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (A' : Finset S) (a : (mapVal A' : Set V)) :
    ∃ a' : (A' : Set S), a'.1.1 = a.1 ∧
      (G.induce (mapVal A' : Set V)).degree a = ((G.induce S).induce (A' : Set S)).degree a' := by
  classical
  obtain ⟨u, huA', hua⟩ := mem_mapVal.mp a.2
  refine ⟨⟨u, huA'⟩, hua, ?_⟩; simp only [← card_neighborFinset_eq_degree]; symm
  exact Finset.card_bij (fun w' _ ↦ ⟨w'.1.1, mem_mapVal.mpr ⟨w'.1, w'.2, rfl⟩⟩)
    (fun w' hw' ↦ (mem_neighborFinset ..).mpr
      (show G.Adj a.1 w'.1.1 from hua ▸ (mem_neighborFinset _ ⟨u, huA'⟩ w').mp hw'))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : _ ↦ x.1) h))) fun w hw ↦
      let ⟨w', hw'A', e⟩ := mem_mapVal.mp w.2; ⟨⟨w', hw'A'⟩, (mem_neighborFinset ..).mpr
        (by change G.Adj u.1 w'.1; rw [hua, e]; exact (mem_neighborFinset _ a w).mp hw),
        Subtype.ext e⟩

private lemma sum_degree_labelGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (col : G.EdgeLabeling (Fin m))
    [∀ γ, DecidableRel (col.labelGraph γ).Adj] (v : V) :
    ∑ γ : Fin m, (col.labelGraph γ).degree v = G.degree v := by
  classical
  simp only [← card_neighborFinset_eq_degree]; rw [← Finset.card_biUnion]
  · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_neighborFinset,
      EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨col ⟨s(v, w), h⟩, h, rfl⟩⟩
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ hne <|
      ((EdgeLabeling.labelGraph_adj v w).mp ((mem_neighborFinset ..).mp h1)).2.symm.trans
        ((EdgeLabeling.labelGraph_adj v w).mp ((mem_neighborFinset ..).mp h2)).2

private lemma sum_card_inter_neighborFinset_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  simp_rw [card_neighborFinset_inter_eq_card_filter, Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]

private lemma card_heavy_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} (hA : 0 < A.card) {c : ℝ} (hc : 0 < c) {d : ℕ}
    (hdeg : ∀ a ∈ A, G.degree a ≤ d) :
    ((Finset.univ.filter fun z : V ↦ c * (A.card : ℝ) < ((G.neighborFinset z ∩ A).card : ℝ)).card :
      ℝ) ≤ (d : ℝ) / c := by
  set B := Finset.univ.filter fun z : V ↦ c * (A.card : ℝ) < ((G.neighborFinset z ∩ A).card : ℝ)
  have hlb : (B.card : ℝ) * (c * (A.card : ℝ)) ≤ ∑ z ∈ B, ((G.neighborFinset z ∩ A).card : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum B _ (c * (A.card : ℝ))
      fun z hz ↦ (Finset.mem_filter.mp hz).2.le
  have hub : ∑ z ∈ B, ((G.neighborFinset z ∩ A).card : ℝ) ≤ (A.card : ℝ) * (d : ℝ) := by
    exact_mod_cast (sum_card_inter_neighborFinset_comm G B A ▸ Finset.sum_le_card_nsmul A _ d
      fun a ha ↦ (Finset.card_le_card Finset.inter_subset_left).trans
        ((G.card_neighborFinset_eq_degree a).trans_le (hdeg a ha)))
  exact (le_div_iff₀ hc).mpr
    (le_of_mul_le_mul_right (by linarith) (by exact_mod_cast hA : (0 : ℝ) < (A.card : ℝ)))

private lemma twice_card_edgeFinset_induce_union {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    2 * (H.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      2 * (H.induce (A : Set V)).edgeFinset.card + 2 * (∑ a ∈ A, (H.neighborFinset a ∩ B).card) +
        2 * (H.induce (B : Set V)).edgeFinset.card := by
  have heq : ∀ X : Finset V,
      2 * (H.induce (X : Set V)).edgeFinset.card = ∑ a ∈ X, (H.neighborFinset a ∩ X).card := by
    intro X; rw [← (H.induce (X : Set V)).sum_degrees_eq_twice_card_edges,
      ← Finset.sum_coe_sort X (fun a ↦ (H.neighborFinset a ∩ X).card)]
    exact Finset.sum_congr rfl fun a _ ↦ degree_induce_finset_eq_card_inter H X a
  have hsplit : ∀ v : V, (H.neighborFinset v ∩ (A ∪ B)).card =
      (H.neighborFinset v ∩ A).card + (H.neighborFinset v ∩ B).card := fun v ↦
    Finset.inter_union_distrib_left (H.neighborFinset v) A B ▸ Finset.card_union_of_disjoint
      (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)
  simp_rw [heq]; rw [Finset.sum_union hAB]; simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_card_inter_neighborFinset_comm H B A]; omega

private lemma isSparseTo_shrink {V : Type*} {G : SimpleGraph V}
    {A A' B B' : Finset V} {c c' : ℝ} (hsp : IsSparseTo G A B c)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hcard : c * (B.card : ℝ) ≤ c' * (B'.card : ℝ)) :
    IsSparseTo G A' B' c' := by
  classical
  rw [isSparseTo_iff] at hsp ⊢
  exact fun a ha ↦ ((Nat.cast_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter _ hB'))).trans (hsp a (hA' ha))).trans hcard

private lemma y_antitone {q t : ℕ} (ht : 2 ≤ t) {y : Fin (q + 1) → ℝ} (hy_pos : ∀ i, 0 < y i)
    (hy_ratio : ∀ i : Fin q, y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    {i j : Fin (q + 1)} (hij : i ≤ j) : y j ≤ y i := by
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  exact (Nat.le_induction (motive := fun b _ ↦ (hb : b ≤ q) → y ⟨b, by omega⟩ ≤ y i)
    (fun _ ↦ le_rfl) (fun k _ ih hk ↦ ((hy_ratio ⟨k, by omega⟩).trans
      (div_le_self (hy_pos _).le (by linarith))).trans (ih (by omega))) j.val hij) (by omega)

end AuxHelpers

/-! ### 2. Single-Color-Target DFS Key Lemma -/

section MulticolourKeyLemma

private lemma mem_dfsPrefix_succ_or {W : Type*} {t s : ℕ} {σ : Fin t ≃ W} (hst : s < t)
    {w : W} (hw : w ∈ dfsPrefix σ (s + 1)) : w = σ ⟨s, hst⟩ ∨ w ∈ dfsPrefix σ s := by
  rw [mem_dfsPrefix_iff] at hw ⊢
  exact (lt_or_ge (σ.symm w).val s).elim Or.inr fun _ ↦
    Or.inl ((σ.apply_symm_apply w).symm.trans (congrArg σ (Fin.ext (by dsimp; omega))))

private lemma extend_mono_embedding {W V : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {t m s : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) (hs1 : 1 ≤ s) (hst : s < t)
    {G : SimpleGraph V} {col : G.EdgeLabeling (Fin m)} {γ : Fin m}
    (φ : T.induce (dfsPrefix σ s) ↪g G) (hmono : col.IsMonochromaticEmbedding γ φ)
    {x : V} (hx_notU : ∀ z : dfsPrefix σ s, φ z ≠ x)
    (hx_adj : (col.labelGraph γ).Adj (φ ⟨hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩),
      hσ.isAncestor_mem_dfsPrefix (by omega) (apply_mem_dfsPrefix_iff.mpr (by dsimp; omega))
        (hσ.treeParent_mem_activePath hs1 hst)⟩) x)
    (hx_nadj : ∀ z : dfsPrefix σ s, z.1 ≠ hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) →
      ¬ G.Adj (φ z) x) :
    ∃ φ' : T.induce (dfsPrefix σ (s + 1)) ↪g G, col.IsMonochromaticEmbedding γ φ' ∧
      (∀ z : dfsPrefix σ s,
        φ' ⟨z.1, mem_dfsPrefix_iff.mpr (Nat.lt_succ_of_lt (mem_dfsPrefix_iff.mp z.2))⟩ = φ z) ∧
      φ' ⟨σ ⟨s, hst⟩, apply_mem_dfsPrefix_iff.mpr (by dsimp; omega)⟩ = x := by
  classical
  let curr : W := σ ⟨s, hst⟩; let par : W := hT.treeParent (σ ⟨0, by omega⟩) curr
  have hpar_mem : par ∈ dfsPrefix σ s := hσ.isAncestor_mem_dfsPrefix (by omega)
    (apply_mem_dfsPrefix_iff.mpr (by dsimp; omega)) (hσ.treeParent_mem_activePath hs1 hst)
  have hcurr_eq : ∀ z : dfsPrefix σ (s + 1), z.1 ∉ dfsPrefix σ s → z.1 = curr := fun z hz ↦
    (mem_dfsPrefix_succ_or hst z.2).resolve_right hz
  have hpar_adj : T.Adj curr par := (hT.adj_treeParent fun h ↦ by
    have := congrArg Fin.val (σ.injective h); dsimp [curr] at this; omega).symm
  have hcurr_adj : ∀ z : dfsPrefix σ s, T.Adj curr z.1 ↔ z.1 = par := fun z ↦
    ⟨fun h ↦ (hσ.existsUnique_adj_mem_dfsPrefix hs1 hst).unique ⟨z.2, h⟩ ⟨hpar_mem, hpar_adj⟩,
      fun h ↦ h ▸ hpar_adj⟩
  have hside : ∀ z : dfsPrefix σ s, G.Adj (φ z) x ↔ T.Adj z.1 curr := fun z ↦ by
    rw [adj_comm (G := T), hcurr_adj z]
    exact ⟨fun h ↦ by_contra fun hne ↦ hx_nadj z hne h, fun heq ↦
      (congrArg φ (Subtype.ext heq : z = ⟨par, hpar_mem⟩)).symm ▸ col.labelGraph_le hx_adj⟩
  let f : dfsPrefix σ (s + 1) → V := fun z ↦ if hz : z.1 ∈ dfsPrefix σ s then φ ⟨z.1, hz⟩ else x
  let φ' : T.induce (dfsPrefix σ (s + 1)) ↪g G :=
    ⟨⟨f, fun a b hab ↦ by
        dsimp only [f] at hab; split_ifs at hab with ha hb hb
        · exact Subtype.ext (congrArg (Subtype.val : dfsPrefix σ s → W) (φ.injective hab))
        · exact (hx_notU ⟨a.1, ha⟩ hab).elim
        · exact (hx_notU ⟨b.1, hb⟩ hab.symm).elim
        · exact Subtype.ext ((hcurr_eq a ha).trans (hcurr_eq b hb).symm)⟩,
      fun {a b} ↦ by
        change G.Adj (f a) (f b) ↔ _; dsimp only [f]; split_ifs with ha hb hb
        · exact φ.map_adj_iff
        · change G.Adj (φ ⟨a.1, ha⟩) x ↔ T.Adj a.1 b.1; rw [hcurr_eq b hb]; exact hside ⟨a.1, ha⟩
        · change G.Adj x (φ ⟨b.1, hb⟩) ↔ T.Adj a.1 b.1
          rw [hcurr_eq a ha, adj_comm (G := G), adj_comm (G := T)]; exact hside ⟨b.1, hb⟩
        · change G.Adj x x ↔ T.Adj a.1 b.1; rw [hcurr_eq a ha, hcurr_eq b hb]; simp⟩
  have hcol_par : ∀ {u v : V} (h : G.Adj u v), s(u, v) = s(φ ⟨par, hpar_mem⟩, x) →
      col.get u v h = γ := fun h hp ↦ by
    rw [EdgeLabeling.get_eq]; convert ((EdgeLabeling.labelGraph_adj _ _).mp hx_adj).2 using 2
    exact Subtype.ext hp
  have hval : ∀ z : dfsPrefix σ (s + 1),
      φ' z = if hz : z.1 ∈ dfsPrefix σ s then φ ⟨z.1, hz⟩ else x := fun _ ↦ rfl
  refine ⟨φ', fun {a b} hab ↦ ?_, fun z ↦ (hval _).trans (dite_eq_left_of_eq_true (eq_true z.2)),
    (hval _).trans (dite_eq_right_of_eq_false (eq_false (by rw [apply_mem_dfsPrefix_iff]; simp)))⟩
  by_cases ha : a.1 ∈ dfsPrefix σ s <;> by_cases hb : b.1 ∈ dfsPrefix σ s
  · have hcol := hmono (show (T.induce (dfsPrefix σ s)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab)
    rw [EdgeLabeling.get_eq] at hcol ⊢
    convert hcol using 2; exact Subtype.ext (by simp only [hval, ha, hb, ↓reduceDIte])
  · exact hcol_par _ (by simp only [hval, ha, hb, ↓reduceDIte]; rw [show (⟨a.1, ha⟩ :
      dfsPrefix σ s) = ⟨par, hpar_mem⟩ from
        Subtype.ext ((hcurr_adj ⟨a.1, ha⟩).mp (hcurr_eq b hb ▸ hab.symm))])
  · exact hcol_par _ (by simp only [hval, ha, hb, ↓reduceDIte]; rw [show (⟨b.1, hb⟩ :
      dfsPrefix σ s) = ⟨par, hpar_mem⟩ from
        Subtype.ext ((hcurr_adj ⟨b.1, hb⟩).mp (hcurr_eq a ha ▸ hab)), Sym2.eq_swap])
  · exact (T.loopless.irrefl curr (by
      change T.Adj a.1 b.1 at hab; rwa [hcurr_eq a ha, hcurr_eq b hb] at hab)).elim

private structure GoodCopy {W V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph W}
    (hT : T.IsTree) {t r k m q : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.EdgeLabeling (Fin m)) (γ : Fin m)
    (y : Fin (q + 1) → ℝ) (d s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) where
  φ : T.induce (dfsPrefix σ s) ↪g G
  hmono : col.IsMonochromaticEmbedding γ φ
  A : ℕ → Finset V
  p : ℕ → Fin q
  hU : ∀ i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩), i < r → ∀ u ∈ A i,
    (col.labelGraph γ).Adj (φ ⟨activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) i,
      hσ.activePathVert_mem_dfsPrefix hs1 hst i⟩) u ∧
    ∀ z : dfsPrefix σ s, φ z ≠ u ∧
      (z.1 ≠ activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) i → ¬ G.Adj (φ z) u)
  hpair : ∀ h i, h < i → i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r →
    Disjoint (A h) (A i) ∧ IsSparseTo G (A i) (A h) (1 / (2 * (t : ℝ) - (s : ℝ)))
  hlevel : ∀ i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩), i < r - 1 →
    (p i).val + 1 ≤ (k - 1) * (i + 1) ∧
    (1 - (s : ℝ) / (2 * (t : ℝ))) * y (p i).castSucc * ((d : ℝ) / (m : ℝ)) ≤ ((A i).card : ℝ) ∧
    ∀ u : (A i : Set V), ((G.induce (A i : Set V)).degree u : ℝ) < y (p i).succ * ((d : ℝ) / m)
  hleaf : r - 1 ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) →
    G.IsIndepSet (A (r - 1) : Set V) ∧ t - s ≤ (A (r - 1)).card

private lemma exists_goodCopy_one {W V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} (hT : T.IsTree) {t r k m q : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t) (hm : 1 ≤ m) (hq : q = (k - 1) * (r - 1))
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : G.EdgeLabeling (Fin m)} {γ : Fin m} [DecidableRel (col.labelGraph γ).Adj]
    {y : Fin (q + 1) → ℝ} (hy_pos : ∀ i, 0 < y i) (hy_lt : ∀ i, y i < 1)
    (hω : G.cliqueNum ≤ k) {d : ℕ} (hd_pos : 1 ≤ d)
    {v₀ : V} (hv₀ : (d : ℝ) / (m : ℝ) ≤ ((col.labelGraph γ).degree v₀ : ℝ)) :
    Nonempty (GoodCopy hT (r := r) (k := k) (m := m) (q := q) hσ G col γ y d
      1 le_rfl (by omega)) := by
  classical
  have hq_ge : k - 1 ≤ q := hq ▸ Nat.le_mul_of_pos_right (k - 1) (by omega)
  let D : Set V := (col.labelGraph γ).neighborSet v₀
  have hD_sub : D ⊆ G.neighborSet v₀ := fun _ hw ↦ col.labelGraph_le hw
  have hdm_pos : (0 : ℝ) < (d : ℝ) / m := div_pos (by exact_mod_cast hd_pos) (by exact_mod_cast hm)
  obtain ⟨a, A', hA'card, hA'deg⟩ := exists_induce_card_ge_and_degree_lt_real (G := G.induce D)
    (k := k - 1) (by omega) (by have := cliqueNum_induce_subset_neighborSet_lt hD_sub; omega)
    (n := fun i : Fin ((k - 1) + 1) ↦ y ⟨i.val, by omega⟩ * ((d : ℝ) / m))
    (fun i ↦ mul_pos (hy_pos _) hdm_pos) (by
      rw [(col.labelGraph γ).card_neighborSet_eq_degree]
      exact ((mul_le_mul_of_nonneg_right (hy_lt _).le hdm_pos.le).trans_eq (one_mul _)).trans hv₀)
  let p₀ : Fin q := ⟨a.val, by omega⟩
  have hA'card' : y p₀.castSucc * ((d : ℝ) / m) ≤ (A'.card : ℝ) := hA'card
  have hpref1 : ∀ z : dfsPrefix σ 1, z.1 = σ ⟨0, by omega⟩ := fun z ↦
    (σ.apply_symm_apply z.1).symm.trans (congrArg σ (Fin.ext (by
      have := mem_dfsPrefix_iff.mp z.2; dsimp; omega)))
  let φ : T.induce (dfsPrefix σ 1) ↪g G :=
    ⟨⟨fun _ ↦ v₀, fun x y _ ↦ Subtype.ext ((hpref1 x).trans (hpref1 y).symm)⟩, fun {x y} ↦ by
      change G.Adj v₀ v₀ ↔ T.Adj x.1 y.1; rw [hpref1 x, hpref1 y]; simp⟩
  have hdist0 : T.dist (σ ⟨0, by omega⟩) (σ ⟨1 - 1, by omega⟩) = 0 := by simp
  exact ⟨⟨φ, fun {x y} hxy ↦ (T.loopless.irrefl _ (by
      change T.Adj x.1 y.1 at hxy; rwa [hpref1 x, hpref1 y] at hxy)).elim,
    fun _ ↦ mapVal A', fun _ ↦ p₀,
    fun i hi _ u hu ↦ let ⟨w, _, hw⟩ := mem_mapVal.mp hu; ⟨hw ▸ w.2, fun z ↦
      ⟨fun h ↦ (hD_sub w.2).ne (h.trans hw.symm), fun hz ↦ (hz ((hpref1 z).trans (by
        rw [hdist0] at hi; rw [show i = 0 by omega, activePathVert_zero]))).elim⟩⟩,
    fun _ _ _ hi _ ↦ (by rw [hdist0] at hi; omega),
    fun i hi _ ↦ ⟨by
        rw [hdist0] at hi; obtain rfl : i = 0 := by omega
        have := a.isLt; dsimp [p₀]; rw [mul_one]; omega,
      by
        rw [Finset.card_map, Nat.cast_one]
        nlinarith [hA'card', mul_pos (hy_pos p₀.castSucc) hdm_pos,
          show (0 : ℝ) ≤ 1 / (2 * (t : ℝ)) by positivity],
      fun u ↦ let ⟨u', _, h⟩ := degree_induce_mapVal (G := G) A' u; h.symm ▸ hA'deg u'⟩,
    fun hge ↦ (by rw [hdist0] at hge; omega)⟩⟩

private lemma exists_goodCopy_step {W V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} (hT : T.IsTree) {t r k m q : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t) (hm : 1 ≤ m) (hq : q = (k - 1) * (r - 1))
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ)
    (hecc : T.eccent (σ ⟨0, by omega⟩) ≤ (r : ℕ∞))
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : G.EdgeLabeling (Fin m)} {γ : Fin m} [DecidableRel (col.labelGraph γ).Adj]
    {y : Fin (q + 1) → ℝ} (hy_pos : ∀ i, 0 < y i)
    (hy_ratio : ∀ i : Fin q, y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hω : G.cliqueNum ≤ k) {d : ℕ} (hmaxdeg : ∀ u : V, G.degree u ≤ d)
    (hd : 6 * (t : ℝ) * (m : ℝ) / y ⟨q - 1, by
      have : 1 ≤ q := hq ▸ Nat.mul_pos (by omega) (by omega); omega⟩ ≤ (d : ℝ))
    (hno : ¬ ∃ (p : Fin q) (A B : Finset V),
      Disjoint A B ∧ y p.castSucc * ((d : ℝ) / (m : ℝ)) / 2 ≤ (A.card : ℝ) ∧
      (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) ∧
      (∀ a : (A : Set V),
        ((G.induce (A : Set V)).degree a : ℝ) < y p.succ * ((d : ℝ) / (m : ℝ))) ∧
      (∀ a ∈ A, (((col.labelGraph γ).neighborFinset a \ (A ∪ B)).card : ℝ) <
        max (y p.succ * ((d : ℝ) / (m : ℝ))) ((k : ℝ) ^ t)))
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (gc : GoodCopy hT (r := r) (k := k) (m := m) (q := q) hσ G col γ y d s hs1 hst.le) :
    Nonempty (GoodCopy hT (r := r) (k := k) (m := m) (q := q) hσ G col γ y d
      (s + 1) (by omega) hst) := by
  classical
  have hq_pos : 1 ≤ q := hq ▸ Nat.mul_pos (by omega) (by omega)
  have ⟨hm_pos, ht_pos, hs1_le_t⟩ : (0 : ℝ) < m ∧ (0 : ℝ) < t ∧ (s : ℝ) + 1 ≤ t :=
    ⟨by exact_mod_cast hm, by exact_mod_cast (by omega : 0 < t), by exact_mod_cast hst⟩
  have ⟨h2ts_pos, h2ts1_pos⟩ : (0 : ℝ) < 2 * (t : ℝ) - s ∧ (0 : ℝ) < 2 * (t : ℝ) - ((s + 1 : ℕ) : ℝ)
    := ⟨by linarith, by push_cast; linarith⟩
  have hd_ge1 : 1 ≤ d := Nat.succ_le_of_lt (by
    exact_mod_cast lt_of_lt_of_le (div_pos (by positivity) (hy_pos ⟨q - 1, by omega⟩)) hd)
  let dm : ℝ := (d : ℝ) / (m : ℝ); let αs : ℝ := 1 / (2 * (t : ℝ) - (s : ℝ))
  let del (x : V) : Finset V := insert x (G.neighborFinset x)
  have ⟨hdm_pos, hαs_pos, hfac_nonneg⟩ : 0 < dm ∧ 0 < αs ∧ 0 ≤ 1 - αs :=
    ⟨div_pos (by exact_mod_cast hd_ge1) hm_pos, by dsimp [αs]; positivity,
      by dsimp [αs]; linarith [(div_le_one h2ts_pos).mpr (by linarith : (1 : ℝ) ≤ 2 * t - s)]⟩
  let ρ : W := σ ⟨0, by omega⟩; let prev : W := σ ⟨s - 1, by omega⟩
  let curr : W := σ ⟨s, hst⟩; let j : ℕ := T.dist ρ (hT.treeParent ρ curr)
  obtain ⟨hj_le_ℓ, hv_j, hdist_s1', hv_eq, hv_curr⟩ := hσ.activePathVert_step hs1 hst
  have hdist_s1 : T.dist (σ ⟨0, by omega⟩) (σ ⟨s + 1 - 1, by omega⟩) = j + 1 := by
    simpa only [Nat.add_sub_cancel] using hdist_s1'
  have hj_lt_r : j < r := hσ.parent_idx_lt_of_eccent_le hs1 hst hecc
  have hj_le : j ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) := hj_le_ℓ
  have hshrink_lt : ∀ x ∈ gc.A j, ∀ i < j,
      (1 - αs) * ((gc.A i).card : ℝ) ≤ ((gc.A i \ del x).card : ℝ) := fun x hx i hij ↦ by
    have hx_not : x ∉ gc.A i := Finset.disjoint_right.mp (gc.hpair i j hij hj_le_ℓ hj_lt_r).1 hx
    have hsdiff : gc.A i \ del x = gc.A i \ (G.neighborFinset x ∩ gc.A i) := by
      ext w; simp only [del, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter]
      exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, fun ⟨h1, _⟩ ↦ h (Or.inr h1)⟩,
        fun ⟨hw, h⟩ ↦ ⟨hw, by rintro (rfl | h1); exacts [hx_not hw, h ⟨h1, hw⟩]⟩⟩
    rw [hsdiff, Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
    have hsp := (isSparseTo_iff G (gc.A j) (gc.A i) αs).mp (gc.hpair i j hij hj_le_ℓ hj_lt_r).2 x hx
    rw [← card_neighborFinset_inter_eq_card_filter] at hsp; linarith
  have mkGC : ∀ (x : V) (A_new : Finset V) (p_new : Fin q), x ∈ gc.A j →
      (∀ i ≤ j, i < r - 1 → (1 - αs) * ((gc.A i).card : ℝ) ≤ ((gc.A i \ del x).card : ℝ)) →
      (j = r - 1 → G.IsIndepSet ((gc.A (r - 1) \ del x : Finset V) : Set V) ∧
        t - (s + 1) ≤ (gc.A (r - 1) \ del x).card) →
      (j < r - 1 →
        (∀ u ∈ A_new, (col.labelGraph γ).Adj x u ∧
          ∀ z : dfsPrefix σ s, gc.φ z ≠ u ∧ ¬ G.Adj (gc.φ z) u) ∧
        (∀ h ≤ j, IsSparseTo G A_new (gc.A h) αs) ∧
        (j + 1 = r - 1 → G.IsIndepSet (A_new : Set V) ∧ t - (s + 1) ≤ A_new.card) ∧
        (j + 1 < r - 1 → p_new.val + 1 ≤ (k - 1) * (j + 2) ∧
          (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y p_new.castSucc * dm ≤ (A_new.card : ℝ) ∧
          ∀ u : (A_new : Set V), ((G.induce (A_new : Set V)).degree u : ℝ) < y p_new.succ * dm)) →
      Nonempty (GoodCopy hT (r := r) (k := k) (m := m) (q := q) hσ G col γ y d
        (s + 1) (by omega) hst) := fun x A_new p_new hx hshrink_le hleaf_old hnew ↦ by
    have hUx := gc.hU j hj_le_ℓ hj_lt_r x hx
    obtain ⟨φ', hmono', hφ'_old, hφ'_curr⟩ := extend_mono_embedding hT hσ hs1 hst gc.φ gc.hmono
      (fun z ↦ (hUx.2 z).1) (by convert hUx.1 using 2; exact Subtype.ext hv_j.symm)
      (fun z hz ↦ (hUx.2 z).2 (hv_j.symm ▸ hz))
    have hφ'_at_curr : ∀ z : dfsPrefix σ (s + 1), z.1 ∉ dfsPrefix σ s → φ' z = x := fun z hzs ↦ by
      rw [show z = ⟨curr, apply_mem_dfsPrefix_iff.mpr (by dsimp; omega)⟩ from
        Subtype.ext ((mem_dfsPrefix_succ_or hst z.2).resolve_right hzs), hφ'_curr]
    let A' : ℕ → Finset V := fun i ↦ if i = j + 1 then A_new else gc.A i \ del x
    let p' : ℕ → Fin q := fun i ↦ if i = j + 1 then p_new else gc.p i
    have hact_eq : ∀ i, activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s + 1 - 1, by omega⟩) i =
        activePathVert hT ρ curr i := fun _ ↦ by simp only [Nat.add_sub_cancel, ρ, curr]
    refine ⟨⟨φ', hmono', A', p', ?_, ?_, ?_, ?_⟩⟩
    · intro i hi hir u hu; rw [hdist_s1] at hi
      rcases eq_or_ne i (j + 1) with rfl | hi1
      · simp only [A', ↓reduceIte] at hu; have hpr := (hnew (by omega)).1 u hu
        refine ⟨(by convert hφ'_curr using 2; exact Subtype.ext ((hact_eq (j + 1)).trans hv_curr) :
          φ' ⟨activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s + 1 - 1, by omega⟩) (j + 1), _⟩ = x) ▸
            hpr.1, fun z ↦ ⟨fun hzeq ↦ ?_, fun hz ↦ ?_⟩⟩
        · by_cases hzs : z.1 ∈ dfsPrefix σ s
          · exact (hpr.2 ⟨z.1, hzs⟩).1 ((hφ'_old ⟨z.1, hzs⟩).symm.trans hzeq)
          · exact (col.labelGraph γ).loopless.irrefl x
              (((hφ'_at_curr z hzs).symm.trans hzeq) ▸ hpr.1)
        · rw [hact_eq, hv_curr] at hz
          have hzs := (mem_dfsPrefix_succ_or hst z.2).resolve_left hz
          rw [hφ'_old ⟨z.1, hzs⟩]; exact (hpr.2 ⟨z.1, hzs⟩).2
      · simp only [A', hi1, ↓reduceIte] at hu; obtain ⟨huA, huD⟩ := Finset.mem_sdiff.mp hu
        have hact := (hact_eq i).trans (hv_eq i (show i ≤ j by omega))
        have hUi := gc.hU i ((show i ≤ j by omega).trans hj_le) hir u huA
        refine ⟨((hφ'_old ⟨_, hact.symm ▸ hσ.activePathVert_mem_dfsPrefix hs1 hst.le i⟩).trans
          (congrArg gc.φ (Subtype.ext hact)) : φ' ⟨_, hσ.activePathVert_mem_dfsPrefix (by omega)
            hst i⟩ = gc.φ ⟨_, hσ.activePathVert_mem_dfsPrefix hs1 hst.le i⟩) ▸ hUi.1,
          fun z ↦ ⟨fun hzeq ↦ ?_, fun hz ↦ ?_⟩⟩
        · by_cases hzs : z.1 ∈ dfsPrefix σ s
          · exact (hUi.2 ⟨z.1, hzs⟩).1 ((hφ'_old ⟨z.1, hzs⟩).symm.trans hzeq)
          · exact huD (Finset.mem_insert.mpr (Or.inl (hzeq.symm.trans (hφ'_at_curr z hzs))))
        · by_cases hzs : z.1 ∈ dfsPrefix σ s
          · rw [hφ'_old ⟨z.1, hzs⟩]; exact (hUi.2 ⟨z.1, hzs⟩).2 (by rwa [hact] at hz)
          · rw [hφ'_at_curr z hzs]
            exact (mem_neighborFinset G x u).not.mp fun h ↦ huD (Finset.mem_insert_of_mem h)
    · intro h i hhi hi hir; rw [hdist_s1] at hi; have hhne : h ≠ j + 1 := by omega
      have hshr : αs * ((gc.A h).card : ℝ) ≤
          (1 / (2 * (t : ℝ) - ((s + 1 : ℕ) : ℝ))) * ((gc.A h \ del x).card : ℝ) :=
        (by dsimp [αs]; field_simp [h2ts1_pos.ne', h2ts_pos.ne']; push_cast; ring :
          (1 / (2 * (t : ℝ) - ((s + 1 : ℕ) : ℝ))) * ((1 - αs) * ((gc.A h).card : ℝ)) =
            αs * ((gc.A h).card : ℝ)) ▸
        mul_le_mul_of_nonneg_left (hshrink_le h (by omega) (by omega)) (by positivity)
      rcases eq_or_ne i (j + 1) with rfl | hi1
      · simp only [A', hhne, ↓reduceIte]
        exact ⟨Finset.disjoint_left.mpr fun u hu1 hu2 ↦ (Finset.mem_sdiff.mp hu1).2
          (Finset.mem_insert_of_mem ((mem_neighborFinset G x u).mpr
            (col.labelGraph_le ((hnew (by omega)).1 u hu2).1))),
          isSparseTo_shrink ((hnew (by omega)).2.1 h (by omega)) Finset.Subset.rfl
            Finset.sdiff_subset hshr⟩
      · simpa only [A', hi1, hhne, ↓reduceIte] using
          ⟨(gc.hpair h i hhi ((show i ≤ j by omega).trans hj_le) hir).1.mono
            Finset.sdiff_subset Finset.sdiff_subset,
          isSparseTo_shrink (gc.hpair h i hhi ((show i ≤ j by omega).trans hj_le) hir).2
            Finset.sdiff_subset Finset.sdiff_subset hshr⟩
    · intro i hi hir1; rw [hdist_s1] at hi
      rcases eq_or_ne i (j + 1) with rfl | hi1
      · have hsub : A' (j + 1) ⊆ A_new := by simp [A']
        have hnw := (hnew (by omega)).2.2.2 hir1
        exact ⟨by simpa only [p', ↓reduceIte] using hnw.1,
          by simpa only [A', p', ↓reduceIte] using hnw.2.1, fun u ↦ by
          simpa only [p', ↓reduceIte] using lt_of_le_of_lt
            (Nat.cast_le.mpr (degree_induce_mono G hsub u)) (hnw.2.2 ⟨u.1, hsub u.2⟩)⟩
      · have hsub : A' i ⊆ gc.A i := by simp [A', hi1, Finset.sdiff_subset]
        have hlv := gc.hlevel i ((show i ≤ j by omega).trans hj_le) hir1
        refine ⟨by simpa only [p', hi1, ↓reduceIte] using hlv.1, ?_, fun u ↦ by
          simpa only [p', hi1, ↓reduceIte] using lt_of_le_of_lt
            (Nat.cast_le.mpr (degree_induce_mono G hsub u)) (hlv.2.2 ⟨u.1, hsub u.2⟩)⟩
        simp only [A', p', hi1, ↓reduceIte]
        have hratio : (1 - αs) * (1 - (s : ℝ) / (2 * (t : ℝ))) =
            1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ)) := by
          dsimp [αs]; push_cast; field_simp [h2ts_pos.ne', ht_pos.ne']; ring
        exact ((by rw [← hratio]; ring : _ = _).trans_le
          (mul_le_mul_of_nonneg_left hlv.2.1 hfac_nonneg)).trans (hshrink_le i (by omega) hir1)
    · intro hge; rw [hdist_s1] at hge; by_cases hj1 : j + 1 = r - 1
      · simpa only [A', ← hj1, ↓reduceIte] using (hnew (by omega)).2.2.1 hj1
      · simpa only [A', show r - 1 ≠ j + 1 by omega, ↓reduceIte] using hleaf_old (by omega)
  by_cases hj_leaf : j = r - 1
  · have hleaf := gc.hleaf (hj_leaf ▸ hj_le_ℓ)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (gc.A j).card by rw [hj_leaf]; omega)
    refine mkGC x ∅ (gc.p j) hx (fun i _ _ ↦ hshrink_lt x hx i (by omega))
      (fun _ ↦ ⟨hleaf.1.mono (Finset.coe_subset.mpr Finset.sdiff_subset), ?_⟩) (fun h ↦ by omega)
    have herase : gc.A (r - 1) \ del x = (gc.A (r - 1)).erase x := by
      ext w; simp only [del, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        mem_neighborFinset]
      exact ⟨fun ⟨hw, h⟩ ↦ ⟨fun he ↦ h (Or.inl he), hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, by
        rintro (rfl | hadj); exacts [hne rfl, hleaf.1 (hj_leaf ▸ hx) hw hne.symm hadj]⟩⟩
    rw [herase, Finset.card_erase_of_mem (hj_leaf ▸ hx)]; have := hleaf.2; omega
  · have hj_lt_r1 : j < r - 1 := by omega
    have hlv_j := gc.hlevel j hj_le_ℓ hj_lt_r1
    let U_fin : Finset V := Finset.univ.image fun i : Fin s ↦
      gc.φ ⟨σ ⟨i.val, by omega⟩, apply_mem_dfsPrefix_iff.mpr (by dsimp; exact i.isLt)⟩
    have hU_mem : ∀ z : dfsPrefix σ s, gc.φ z ∈ U_fin := fun z ↦
      Finset.mem_image.mpr ⟨⟨(σ.symm z.1).val, mem_dfsPrefix_iff.mp z.2⟩,
        Finset.mem_univ _, congrArg gc.φ (Subtype.ext (by simp))⟩
    let B_U : Finset V := U_fin ∪ U_fin.biUnion fun u ↦ G.neighborFinset u
    let B_heavy : ℕ → Finset V := fun i ↦ Finset.univ.filter fun z : V ↦
      αs * ((gc.A i).card : ℝ) < ((G.neighborFinset z ∩ gc.A i).card : ℝ)
    let B_raw : Finset V := B_U ∪ (Finset.range (j + 1)).biUnion B_heavy
    let B : Finset V := B_raw \ gc.A j
    have hB_card : (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) := by
      have hBU : (B_U.card : ℝ) ≤ (s : ℝ) * ((d : ℝ) + 1) := by
        have hbi := Finset.card_biUnion_le_card_mul U_fin (fun u ↦ G.neighborFinset u) d
          fun u _ ↦ (G.card_neighborFinset_eq_degree u).trans_le (hmaxdeg u)
        have hun := Finset.card_union_le U_fin (U_fin.biUnion fun u ↦ G.neighborFinset u)
        exact_mod_cast ((by linarith : B_U.card ≤ U_fin.card * (d + 1)).trans
          (Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))))
      have hraw : (B.card : ℝ) ≤
          (B_U.card : ℝ) + ∑ i ∈ Finset.range (j + 1), ((B_heavy i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_h : ∑ i ∈ Finset.range (j + 1), ((B_heavy i).card : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) * ((2 * (t : ℝ) - s) * (d : ℝ)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range (j + 1)) _
          ((2 * (t : ℝ) - s) * (d : ℝ)) fun i hi ↦ by
            have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hAi_pos : 0 < (gc.A i).card := by
              have h1s : (0 : ℝ) < 1 - (s : ℝ) / (2 * (t : ℝ)) :=
                sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
              exact_mod_cast lt_of_lt_of_le (mul_pos (mul_pos h1s (hy_pos _)) hdm_pos)
                (gc.hlevel i (hi'.trans hj_le_ℓ) (by omega)).2.1
            simpa [B_heavy, αs, div_div_eq_mul_div, mul_comm] using
              card_heavy_le hAi_pos hαs_pos (fun a _ ↦ hmaxdeg a)
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
        have h' : ((j + 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : j + 2 ≤ r)
        push_cast at h' ⊢; linarith
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge1
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have h2 := (mul_le_mul_of_nonneg_right hj1 (by positivity : 0 ≤ (2 * (t : ℝ) - s) * d)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith : (2 * (t : ℝ) - s) * d ≤ 2 * t * d) (by linarith))
      nlinarith
    have hAj_half : y (gc.p j).castSucc * dm / 2 ≤ ((gc.A j).card : ℝ) := by
      have hhalf : (1 : ℝ) / 2 ≤ 1 - (s : ℝ) / (2 * (t : ℝ)) := by
        linarith [(div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)
          (by positivity : (0 : ℝ) < 2)).mpr (by linarith : (s : ℝ) * 2 ≤ 1 * (2 * t))]
      nlinarith [hlv_j.2.1, mul_pos (hy_pos (gc.p j).castSucc) hdm_pos]
    obtain ⟨x, hx, hx_deg⟩ : ∃ x ∈ gc.A j, max (y (gc.p j).succ * dm) ((k : ℝ) ^ t) ≤
        (((col.labelGraph γ).neighborFinset x \ (gc.A j ∪ B)).card : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hno ⟨gc.p j, gc.A j, B, Finset.disjoint_sdiff, hAj_half, hB_card, hlv_j.2.2, hlt⟩
    let C : Finset V := (col.labelGraph γ).neighborFinset x \ (gc.A j ∪ B)
    have hC_disj : Disjoint C B_raw := Finset.disjoint_left.mpr fun u hu huB ↦
      (Finset.mem_sdiff.mp hu).2 ((Finset.union_sdiff_self_eq_union (s := gc.A j)
        (t := B_raw)) ▸ Finset.mem_union_right _ huB)
    have hC_Nγ : ∀ u ∈ C, (col.labelGraph γ).Adj x u := fun u hu ↦
      (mem_neighborFinset (col.labelGraph γ) x u).mp (Finset.mem_sdiff.mp hu).1
    have hshrink_j : (1 - αs) * ((gc.A j).card : ℝ) ≤ ((gc.A j \ del x).card : ℝ) := by
      have hle : ((gc.A j ∩ del x).card : ℝ) ≤
          ((G.induce (gc.A j : Set V)).degree ⟨x, hx⟩ : ℝ) + 1 := by
        have hsub : gc.A j ∩ del x ⊆ insert x (G.neighborFinset x ∩ gc.A j) := fun u hu ↦
          let ⟨huA, huI⟩ := Finset.mem_inter.mp hu
          (Finset.mem_insert.mp huI).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
            fun h ↦ Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨h, huA⟩)
        exact_mod_cast (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans_eq (by rw [degree_induce_finset_eq_card_inter]))
      have h1 : y (gc.p j).succ * dm ≤ y (gc.p j).castSucc * dm / (3 * (t : ℝ)) :=
        (mul_le_mul_of_nonneg_right (hy_ratio (gc.p j)) hdm_pos.le).trans_eq (by ring)
      have h2 : (1 : ℝ) ≤ y (gc.p j).castSucc * dm / (6 * (t : ℝ)) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (t : ℝ))).mpr <| by
          have hdm_q : 6 * (t : ℝ) ≤ y ⟨q - 1, by omega⟩ * dm := by
            dsimp [dm]; rw [mul_div_assoc', le_div_iff₀ hm_pos]
            linarith [(div_le_iff₀ (hy_pos ⟨q - 1, by omega⟩)).mp hd]
          rw [one_mul]
          exact hdm_q.trans (mul_le_mul_of_nonneg_right (y_antitone ht hy_pos hy_ratio
            (Fin.mk_le_mk.mpr (by omega) : (gc.p j).castSucc ≤ ⟨q - 1, by omega⟩)) hdm_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hlv_j.2.1 hαs_pos.le
      have hid : y (gc.p j).castSucc * dm / (3 * (t : ℝ)) +
          y (gc.p j).castSucc * dm / (6 * (t : ℝ)) =
          αs * ((1 - (s : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * dm) := by
        have : 2 * (t : ℝ) - (s : ℝ) ≠ 0 := h2ts_pos.ne'
        have : (t : ℝ) ≠ 0 := ht_pos.ne'
        have hα : αs * (1 - (s : ℝ) / (2 * (t : ℝ))) = (2 * (t : ℝ))⁻¹ := by
          dsimp only [αs]; field_simp
        rw [show αs * ((1 - (s : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * dm) =
          (αs * (1 - (s : ℝ) / (2 * (t : ℝ)))) * (y (gc.p j).castSucc * dm) by ring, hα]
        field_simp; ring
      have hsdiff_card : ((gc.A j \ del x).card : ℝ) =
          ((gc.A j).card : ℝ) - ((gc.A j ∩ del x).card : ℝ) := by
        rw [← Finset.sdiff_inter_self_left, Finset.card_sdiff_of_subset Finset.inter_subset_left,
          Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
      linarith [hlv_j.2.2 ⟨x, hx⟩]
    have hshrink_all : ∀ i ≤ j, i < r - 1 →
        (1 - αs) * ((gc.A i).card : ℝ) ≤ ((gc.A i \ del x).card : ℝ) := fun i hij _ ↦
      hij.eq_or_lt.elim (fun h ↦ h ▸ hshrink_j) (hshrink_lt x hx i)
    have hC_props : (∀ u ∈ C, (col.labelGraph γ).Adj x u ∧
        (∀ z : dfsPrefix σ s, gc.φ z ≠ u ∧ ¬ G.Adj (gc.φ z) u)) ∧
        (∀ h ≤ j, IsSparseTo G C (gc.A h) αs) :=
      ⟨fun u hu ↦ ⟨hC_Nγ u hu, fun z ↦ ⟨fun hzeq ↦ Finset.disjoint_left.mp hC_disj hu
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hzeq ▸ hU_mem z))),
        fun hadj ↦ Finset.disjoint_left.mp hC_disj hu (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨gc.φ z, hU_mem z, (mem_neighborFinset G _ _).mpr hadj⟩)))⟩⟩,
        fun h hh ↦ (isSparseTo_iff G C (gc.A h) αs).mpr fun u hu ↦ by
          rw [← card_neighborFinset_inter_eq_card_filter]
          simpa [B_heavy] using (fun hb ↦ Finset.disjoint_left.mp hC_disj hu
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨h, Finset.mem_range.mpr (by omega), hb⟩)) : u ∉ B_heavy h)⟩
    by_cases hj1_leaf : j + 1 = r - 1
    · obtain ⟨S', hS'⟩ := exists_isNIndepSet_of_cliqueNum_le_of_pow_le hk (by omega : 1 ≤ t)
        ((G.cliqueNum_induce_le _).trans hω) (show k ^ t ≤ Fintype.card (C : Set V) by
          rw [card_coe_finset]; exact_mod_cast (le_max_right _ _).trans hx_deg)
      exact mkGC x (mapVal S') (gc.p j) hx hshrink_all (fun h ↦ by omega)
        (fun _ ↦ ⟨fun u hu ↦ hC_props.1 u (mapVal_subset S' hu),
          fun h hh ↦ (hC_props.2 h hh).subset_left (mapVal_subset S'),
          fun _ ↦ ⟨isIndepSet_mapVal hS'.1, by rw [Finset.card_map, hS'.2]; omega⟩,
          fun h ↦ by omega⟩)
    · have hpj_b := hlv_j.1
      have hωC : (G.induce (C : Set V)).cliqueNum ≤ k - 1 := by
        have := cliqueNum_induce_subset_neighborSet_lt
          (fun u (hu : u ∈ (C : Set V)) ↦ col.labelGraph_le (hC_Nγ u hu)); omega
      have h12 : (k - 1) * (j + 1) + (k - 1) = (k - 1) * (j + 2) := by ring
      have h2r : (k - 1) * (j + 2) ≤ (k - 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
      obtain ⟨a, A', hA'card, hA'deg⟩ := exists_induce_card_ge_and_degree_lt_real
        (G := G.induce (C : Set V)) (k := k - 1) (by omega) hωC
        (n := fun i : Fin ((k - 1) + 1) ↦ y ⟨(gc.p j).val + 1 + i.val, by omega⟩ * dm)
        (fun i ↦ mul_pos (hy_pos _) hdm_pos)
        (by rw [card_coe_finset]; exact (le_max_left _ _).trans hx_deg)
      let p_new : Fin q := ⟨(gc.p j).val + 1 + a.val, by omega⟩
      have hA'card' : y p_new.castSucc * dm ≤ (A'.card : ℝ) := hA'card
      exact mkGC x (mapVal A') p_new hx hshrink_all (fun h ↦ by omega)
        (fun _ ↦ ⟨fun u hu ↦ hC_props.1 u (mapVal_subset A' hu),
          fun h hh ↦ (hC_props.2 h hh).subset_left (mapVal_subset A'), fun h ↦ by omega,
          fun _ ↦ ⟨by dsimp [p_new]; omega, by
            rw [Finset.card_map]
            nlinarith [hA'card', mul_pos (hy_pos p_new.castSucc) hdm_pos,
              show (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ)) by positivity],
            fun u ↦ let ⟨u', _, h⟩ := degree_induce_mapVal (G := G) A' u; h.symm ▸ hA'deg u'⟩⟩)

/-- **Single-color-target multicolour DFS key lemma** (multicolour analogue of `\label{lem:key1}`).
If a finite graph `G` with clique number at most `k` and maximum degree at most `d` has a
`Fin m`-edge-labeling `col` avoiding a color-`γ` monochromatic induced copy of a tree `T` of order
`t` and radius at most `r`, and contains a vertex `v₀` of color-`γ` degree at least `d / m` with
`d ≥ 6 t m / y_{q - 1}`, then there exist `p : Fin q` and disjoint `A, B ⊆ V(G)` with
`|A| ≥ y_{p} (d / m) / 2`, `|B| ≤ 2 r t d`, maximum degree `< y_{p + 1} (d / m)` in `G[A]`, and
every vertex in `A` having fewer than `max (y_{p + 1} (d / m)) (k ^ t)` color-`γ` neighbors
outside `A ∪ B`. -/
theorem exists_multicolour_sparse_pair {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} (hT : T.IsTree) {k r t m : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hcardW : Fintype.card W = t) (hrad : T.radius ≤ (r : ℕ∞))
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_pos : ∀ i, 0 < y i) (hy_lt : ∀ i, y i < 1)
    (hy_ratio : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : G.EdgeLabeling (Fin m)} {γ : Fin m} [DecidableRel (col.labelGraph γ).Adj]
    (hfree : ¬ col.HasMonochromaticIndCopy T γ)
    (hω : G.cliqueNum ≤ k) {d : ℕ} (hmaxdeg : ∀ u : V, G.degree u ≤ d)
    {v₀ : V} (hv₀ : (d : ℝ) / (m : ℝ) ≤ ((col.labelGraph γ).degree v₀ : ℝ))
    (hd : 6 * (t : ℝ) * (m : ℝ) / y ⟨(k - 1) * (r - 1) - 1, by
      have : 1 ≤ (k - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
      omega⟩ ≤ (d : ℝ)) :
    ∃ (p : Fin ((k - 1) * (r - 1))) (A B : Finset V),
      Disjoint A B ∧ y p.castSucc * ((d : ℝ) / (m : ℝ)) / 2 ≤ (A.card : ℝ) ∧
      (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) ∧
      (∀ a : (A : Set V),
        ((G.induce (A : Set V)).degree a : ℝ) < y p.succ * ((d : ℝ) / (m : ℝ))) ∧
      (∀ a ∈ A, (((col.labelGraph γ).neighborFinset a \ (A ∪ B)).card : ℝ) <
        max (y p.succ * ((d : ℝ) / (m : ℝ))) ((k : ℝ) ^ t)) := by
  classical
  by_contra hno
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨ρ, hρ_ecc⟩ := exists_eccent_le_of_radius_le hrad
  obtain ⟨σ₀, hσ₀_root, hσ₀_dfs⟩ := exists_isDfsEnumeration hT ρ
  let σ : Fin t ≃ W := (finCongr hcardW.symm).trans σ₀
  have hσ_root : σ ⟨0, by omega⟩ = ρ := by simpa [σ] using hσ₀_root
  have hσ_dfs : IsDfsEnumeration hT σ := (isDfsEnumeration_iff hT σ).mpr fun i hi ↦ by
    obtain ⟨u, hu_s, hu_a⟩ := (isDfsEnumeration_iff hT σ₀).mp hσ₀_dfs (finCongr hcardW.symm i)
      (by simpa [hcardW] using hi)
    exact ⟨u, (hσ₀_root.trans hσ_root.symm) ▸ hu_s, hu_a⟩
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt <| by
    have : 1 ≤ (k - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast lt_of_lt_of_le (div_pos (by positivity)
      (hy_pos ⟨(k - 1) * (r - 1) - 1, by omega⟩)) hd
  have hall : ∀ s : ℕ, (hs1 : 1 ≤ s) → (hst : s ≤ t) →
      Nonempty (GoodCopy hT (r := r) (k := k) (m := m) (q := (k - 1) * (r - 1)) hσ_dfs G col γ y d
        s hs1 hst) := by
    intro s; induction s with
    | zero => intro hs1; omega
    | succ s ih =>
      intro _ hst; rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact exists_goodCopy_one hT hk hr ht hm rfl hσ_dfs hy_pos hy_lt hω hd_pos hv₀
      · obtain ⟨gc⟩ := ih hs_pos (by omega)
        exact exists_goodCopy_step hT hk hr ht hm rfl hσ_dfs (hσ_root ▸ hρ_ecc)
          hy_pos hy_ratio hω hmaxdeg hd hno hs_pos (by omega) gc
  obtain ⟨gc⟩ := hall t (by omega) le_rfl
  let emb : T ↪g T.induce (dfsPrefix σ t) :=
    ⟨⟨fun w ↦ ⟨w, mem_dfsPrefix_iff.mpr (σ.symm w).isLt⟩, fun _ _ h ↦ congrArg Subtype.val h⟩,
      Iff.rfl⟩
  exact hfree ⟨gc.φ.comp emb, gc.hmono.comp_right emb⟩

end MulticolourKeyLemma

/-! ### 3. Vector Degree-Bound Sparsification Step -/

section MulticolourSparsificationStep

/-- **Vector degree-bound sparsification step** (multicolour analogue of `\label{lem:key}`).
Given a finite `Fin m`-edge-coloured graph `(G, col)` with `G.cliqueNum ≤ k`, no monochromatic
induced copy of a tree `T` of order `t` and radius at most `r`, and per-color degree upper bounds
`D : Fin m → ℝ` with `D γ > 0` and at least one `D γ₀ ≥ 1`, there exist a color `γ` with
`1 ≤ D γ`, an index `p : Fin q`, and a subset `S ⊆ V(G)` of size at least
`(20 q r t m² k^t)⁻¹ y_{p} |V(G)|` such that every vertex in `(col.labelGraph γ)[S]` has degree
strictly less than `y_{p + 1} D γ`. -/
theorem exists_multicolour_induce_sparse {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} (hT : T.IsTree) {k r t m : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hcardW : Fintype.card W = t) (hrad : T.radius ≤ (r : ℕ∞))
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_pos : ∀ i, 0 < y i) (hy_lt : ∀ i, y i < 1)
    (hy_ratio : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    {G : SimpleGraph V} {col : G.EdgeLabeling (Fin m)}
    [∀ γ, DecidableRel (col.labelGraph γ).Adj]
    (hfree : col.IsMonochromaticIndFree T) (hω : G.cliqueNum ≤ k)
    {D : Fin m → ℝ} (hD_pos : ∀ γ, 0 < D γ)
    (hD_deg : ∀ γ v, ((col.labelGraph γ).degree v : ℝ) ≤ D γ)
    (hD_ge1 : ∃ γ₀ : Fin m, 1 ≤ D γ₀) :
    ∃ (γ : Fin m) (p : Fin ((k - 1) * (r - 1))) (S : Finset V),
      1 ≤ D γ ∧
      (20 * (((k - 1) * (r - 1) : ℕ) : ℝ) * (r : ℝ) * (t : ℝ) * ((m : ℝ) ^ 2) *
          ((k : ℝ) ^ t))⁻¹ * y p.castSucc * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
      ∀ v : (S : Set V),
        (((col.labelGraph γ).induce (S : Set V)).degree v : ℝ) < y p.succ * D γ := by
  classical
  let q : ℕ := (k - 1) * (r - 1); let R : ℝ := 4 * (r : ℝ) * (t : ℝ) * (m : ℝ)
  let K : ℝ := (k : ℝ) ^ t; let ι := Fin q × Fin m
  have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  have ⟨hr_pos, ht_pos, hm_pos, hq_rpos⟩ : (0 : ℝ) < r ∧ (0 : ℝ) < t ∧ (0 : ℝ) < m ∧ (0 : ℝ) < q :=
    ⟨by exact_mod_cast (by omega : 0 < r), by exact_mod_cast (by omega : 0 < t),
      by exact_mod_cast hm, by exact_mod_cast hq_pos⟩
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hkt_ge4 : (4 : ℝ) ≤ K := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le <|
    (pow_le_pow_right₀ (by norm_num) ht).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) t)
  obtain ⟨γ₀, hγ₀⟩ := hD_ge1
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · exact ⟨γ₀, ⟨0, hq_pos⟩, ∅, hγ₀, by simp [hV0], fun v ↦ False.elim (by simpa using v.2)⟩
  have hpack : ∀ (n : ℕ) (F : Finset V), F.card = n →
      ∃ (C_map D_map : ι → Finset V),
        F.card ≤ ∑ x : ι, ((C_map x).card + (D_map x).card) ∧
        ∀ x, C_map x ⊆ F ∧ D_map x ⊆ F ∧ (0 < (C_map x).card + (D_map x).card → 1 ≤ D x.2) ∧
          R⁻¹ * y x.1.castSucc * ((D_map x).card : ℝ) ≤ ((C_map x).card : ℝ) ∧
          (2 * ((col.labelGraph x.2).induce (C_map x : Set V)).edgeFinset.card : ℝ) ≤
            3 * max (y x.1.succ * D x.2) K * ((C_map x).card : ℝ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hFcard
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · refine ⟨fun _ ↦ ∅, fun _ ↦ ∅, by simp, fun x ↦ ⟨Finset.Subset.rfl, Finset.Subset.rfl,
          fun h ↦ by simp at h, by simp, by
            have h0 : ((col.labelGraph x.2).induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 :=
              Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
                rcases e with ⟨u, _⟩; simpa using u.2)
            simp [h0]⟩⟩
      have hone : ∃ (x₁ : ι) (A B : Finset V),
          A ⊆ F ∧ B ⊆ F ∧ Disjoint A B ∧ A.Nonempty ∧ 1 ≤ D x₁.2 ∧
          R⁻¹ * y x₁.1.castSucc * (B.card : ℝ) ≤ (A.card : ℝ) ∧
          (∀ a : (A : Set V),
            (((col.labelGraph x₁.2).induce (A : Set V)).degree a : ℝ) < y x₁.1.succ * D x₁.2) ∧
          (∀ a ∈ A, (((col.labelGraph x₁.2).neighborFinset a ∩ (F \ (A ∪ B))).card : ℝ) ≤
            max (y x₁.1.succ * D x₁.2) K) := by
        let G_F := G.induce (F : Set V); let col_F := col.induce (F : Set V)
        obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (F : Set V))
          (fun u ↦ G_F.degree u) (let ⟨v, hv⟩ := hFne; ⟨⟨v, hv⟩, Finset.mem_univ _⟩)
        let d' : ℕ := G_F.degree v₀
        have hd'_max : ∀ u : (F : Set V), G_F.degree u ≤ d' := fun u ↦ hv₀_max u (Finset.mem_univ u)
        by_cases hd'_big : 6 * (t : ℝ) * (m : ℝ) / y ⟨q - 1, by omega⟩ ≤ (d' : ℝ)
        · obtain ⟨γ₁, -, hγ₁_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
            (fun γ ↦ (col_F.labelGraph γ).degree v₀) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          have hv₀_γ : (d' : ℝ) / (m : ℝ) ≤ ((col_F.labelGraph γ₁).degree v₀ : ℝ) :=
            (div_le_iff₀ hm_pos).mpr <| by
              have hcast : (d' : ℝ) ≤ (m : ℝ) * ((col_F.labelGraph γ₁).degree v₀ : ℝ) := by
                exact_mod_cast (show G_F.degree v₀ ≤ m * (col_F.labelGraph γ₁).degree v₀ by
                  rw [← sum_degree_labelGraph col_F v₀]
                  simpa using Finset.sum_le_card_nsmul Finset.univ _
                    ((col_F.labelGraph γ₁).degree v₀) fun γ _ ↦ hγ₁_max γ (Finset.mem_univ γ))
              linarith
          have hdm_le_D : (d' : ℝ) / (m : ℝ) ≤ D γ₁ :=
            hv₀_γ.trans ((Nat.cast_le.mpr ((degree_congr (labelGraph_induce col (F : Set V) γ₁)
              v₀).le.trans (degree_induce_le (col.labelGraph γ₁) F v₀))).trans (hD_deg γ₁ v₀.1))
          have hDγ₁_ge1 : 1 ≤ D γ₁ := by
            have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
            have h1 : (1 : ℝ) ≤ 6 * (t : ℝ) / y ⟨q - 1, by omega⟩ :=
              (le_div_iff₀ (hy_pos _)).mpr (by linarith [hy_lt ⟨q - 1, by omega⟩])
            exact (h1.trans ((div_le_div_iff₀ (hy_pos _) hm_pos).mpr
              (by linarith [(div_le_iff₀ (hy_pos ⟨q - 1, by omega⟩)).mp hd'_big]))).trans hdm_le_D
          obtain ⟨p₁, A', B', hdisj', hA'card, hB'card, hA'deg, hA'out⟩ :=
            exists_multicolour_sparse_pair hT hk hr ht hm hcardW hrad hy_pos hy_lt hy_ratio
              (hfree.induce (F : Set V) γ₁) ((G.cliqueNum_induce_le _).trans hω)
              hd'_max hv₀_γ hd'_big
          let A : Finset V := mapVal A'; let B : Finset V := mapVal B'
          have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hAe ↦ by
            have h0 : (A'.card : ℝ) = 0 := by
              exact_mod_cast (by simpa [A] using congrArg Finset.card hAe)
            have hd'_pos := lt_of_lt_of_le (div_pos (by positivity) (hy_pos _)) hd'_big
            linarith [div_pos (mul_pos (hy_pos p₁.castSucc) (div_pos hd'_pos hm_pos)) zero_lt_two]
          refine ⟨(p₁, γ₁), A, B, mapVal_subset A', mapVal_subset B',
            Finset.disjoint_left.mpr fun _ hA hB ↦ let ⟨_, ha, h1⟩ := mem_mapVal.mp hA
              let ⟨_, hb, h2⟩ := mem_mapVal.mp hB
              Finset.disjoint_left.mp hdisj' ha ((Subtype.ext (h2.trans h1.symm)) ▸ hb),
            hA_ne, hDγ₁_ge1, ?_, fun a ↦ ?_, fun a ha ↦ ?_⟩
          · rw [Finset.card_map, Finset.card_map]
            exact ((mul_le_mul_of_nonneg_left hB'card
              (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hy_pos _).le)).trans_eq
              (by dsimp [R]; field_simp [hr_pos.ne', ht_pos.ne', hm_pos.ne']; ring)).trans hA'card
          · obtain ⟨a', -, hdeg_eq⟩ := degree_induce_mapVal (G := G) (S := (F : Set V)) A' a
            exact lt_of_le_of_lt (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le
              (fun _ _ h ↦ col.labelGraph_le h))) ((hdeg_eq.symm ▸ hA'deg a').trans_le
                (mul_le_mul_of_nonneg_left hdm_le_D (hy_pos _).le))
          · obtain ⟨a', ha', rfl⟩ := mem_mapVal.mp ha
            have hle_out : ((col.labelGraph γ₁).neighborFinset a'.1 ∩ (F \ (A ∪ B))).card ≤
                ((col_F.labelGraph γ₁).neighborFinset a' \ (A' ∪ B')).card := by
              rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
              refine Finset.card_le_card fun w hw ↦ ?_
              obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw
              obtain ⟨hwF, hwAB⟩ := Finset.mem_sdiff.mp hwS
              exact mem_mapVal.mpr ⟨⟨w, hwF⟩, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr
                ((labelGraph_induce col (F : Set V) γ₁).symm ▸
                  (mem_neighborFinset _ a'.1 w).mp hwN),
                fun hm ↦ hwAB ((Finset.mem_union.mp hm).elim
                  (fun h ↦ Finset.mem_union_left _ (mem_mapVal.mpr ⟨⟨w, hwF⟩, h, rfl⟩))
                  (fun h ↦ Finset.mem_union_right _ (mem_mapVal.mpr ⟨⟨w, hwF⟩, h, rfl⟩)))⟩, rfl⟩
            exact (Nat.cast_le.mpr hle_out).trans ((hA'out a' ha').le.trans
              (max_le_max_right _ (mul_le_mul_of_nonneg_left hdm_le_D (hy_pos _).le)))
        · push Not at hd'_big; obtain ⟨A', hA'⟩ := G_F.exists_isNIndepSet_indepNum
          let A : Finset V := mapVal A'; let B : Finset V := F \ A
          let p₁ : Fin q := ⟨q - 1, by omega⟩
          have hA'_lb : (F.card : ℝ) / ((d' : ℝ) + 1) ≤ (A.card : ℝ) := by
            rw [Finset.card_map, hA'.2, ← card_coe_finset F]
            exact indepNum_ge_div_maxDegree_add_one (Nat.cast_nonneg d')
              (fun u ↦ by exact_mod_cast hd'_max u)
          have hAB_union : A ∪ B = F := Finset.union_sdiff_of_subset (mapVal_subset A')
          have hB_le : (B.card : ℝ) ≤ (d' : ℝ) * (A.card : ℝ) := by
            have hsum : (A.card : ℝ) + (B.card : ℝ) = (F.card : ℝ) := by
              exact_mod_cast (Finset.card_union_of_disjoint Finset.disjoint_sdiff).symm.trans
                (congrArg Finset.card hAB_union)
            linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (d' : ℝ) + 1)).mp hA'_lb]
          have hA_ne : A.Nonempty := Finset.card_pos.mp <| by
            exact_mod_cast lt_of_lt_of_le
              (div_pos (by exact_mod_cast hFne.card_pos) (by positivity)) hA'_lb
          refine ⟨(p₁, γ₀), A, B, mapVal_subset A', Finset.sdiff_subset, Finset.disjoint_sdiff,
            hA_ne, hγ₀, ?_, fun a ↦ ?_, fun _ _ ↦ by
              rw [hAB_union, Finset.sdiff_self, Finset.inter_empty, Finset.card_empty,
                Nat.cast_zero]
              exact le_trans (by linarith) (le_max_right _ _)⟩
          · have h6le : 6 * (t : ℝ) * (m : ℝ) ≤ R := by
              have : (2 : ℝ) ≤ r := by exact_mod_cast hr
              dsimp [R]; nlinarith [mul_pos ht_pos hm_pos]
            have hid : R⁻¹ * y p₁.castSucc * (6 * (t : ℝ) * (m : ℝ) / y p₁.castSucc * (A.card : ℝ))
                = (6 * (t : ℝ) * (m : ℝ) / R) * (A.card : ℝ) := by
              field_simp [(hy_pos p₁.castSucc).ne', hR_pos.ne']
            exact ((mul_le_mul_of_nonneg_left (hB_le.trans (mul_le_mul_of_nonneg_right hd'_big.le
              (Nat.cast_nonneg _))) (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hy_pos _).le)).trans_eq
              hid).trans ((mul_le_mul_of_nonneg_right ((div_le_one hR_pos).mpr h6le)
                (Nat.cast_nonneg _)).trans_eq (one_mul _))
          · rw [degree_induce_eq_zero_of_isIndepSet (fun u hu v hv hne hadj ↦
              isIndepSet_mapVal hA'.1 hu hv hne (col.labelGraph_le hadj)) a, Nat.cast_zero]
            exact mul_pos (hy_pos _) (hD_pos γ₀)
      obtain ⟨x₁, A, B, hAsub, hBsub, hABdisj, hA_ne, hDγ₁, hratio₁, hdeg₁, hout₁⟩ := hone
      let F' : Finset V := F \ (A ∪ B)
      have hFsum : F'.card + (A.card + B.card) = F.card := Finset.card_union_of_disjoint hABdisj ▸
        Finset.card_sdiff_add_card_eq_card (Finset.union_subset hAsub hBsub)
      obtain ⟨C', D', hcov', hprop'⟩ := ih F'.card (by have := hA_ne.card_pos; omega) F' rfl
      let C_map := Function.update C' x₁ (A ∪ C' x₁); let D_map := Function.update D' x₁ (B ∪ D' x₁)
      have hdisj_A : Disjoint A (C' x₁) := Finset.disjoint_left.mpr fun _ hA hC ↦
        (Finset.mem_sdiff.mp ((hprop' x₁).1 hC)).2 (Finset.mem_union_left _ hA)
      have hdisj_B : Disjoint B (D' x₁) := Finset.disjoint_left.mpr fun _ hB hD ↦
        (Finset.mem_sdiff.mp ((hprop' x₁).2.1 hD)).2 (Finset.mem_union_right _ hB)
      refine ⟨C_map, D_map, ?_, fun x ↦ ?_⟩
      · have hsum_erase : ∑ x ∈ Finset.univ.erase x₁, ((C_map x).card + (D_map x).card) =
            ∑ x ∈ Finset.univ.erase x₁, ((C' x).card + (D' x).card) := Finset.sum_congr rfl
          fun _ hx ↦ by simp only [C_map, D_map, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        have hdiff : ∑ x : ι, ((C_map x).card + (D_map x).card) =
            (A.card + B.card) + ∑ x : ι, ((C' x).card + (D' x).card) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁),
            ← Finset.add_sum_erase _ (fun x ↦ (C' x).card + (D' x).card) (Finset.mem_univ x₁),
            hsum_erase]
          simp only [C_map, D_map, Function.update_self, Finset.card_union_of_disjoint hdisj_A,
            Finset.card_union_of_disjoint hdisj_B]; omega
        omega
      · obtain ⟨hCsub', hDsub', hD1', hrat', hedge'⟩ := hprop' x
        rcases eq_or_ne x x₁ with rfl | h
        · rw [show C_map x = A ∪ C' x from Function.update_self x _ C',
            show D_map x = B ∪ D' x from Function.update_self x _ D']
          refine ⟨Finset.union_subset hAsub (hCsub'.trans Finset.sdiff_subset),
            Finset.union_subset hBsub (hDsub'.trans Finset.sdiff_subset), fun _ ↦ hDγ₁, ?_, ?_⟩
          · simp only [Finset.card_union_of_disjoint hdisj_A,
              Finset.card_union_of_disjoint hdisj_B, Nat.cast_add]; linarith
          · let H := col.labelGraph x.2; let M := max (y x.1.succ * D x.2) K
            have hE_u : (2 * (H.induce ((A ∪ C' x : Finset V) : Set V)).edgeFinset.card : ℝ) =
                (2 * (H.induce (A : Set V)).edgeFinset.card : ℝ) +
                  2 * (∑ a ∈ A, ((H.neighborFinset a ∩ C' x).card : ℝ)) +
                  (2 * (H.induce (C' x : Set V)).edgeFinset.card : ℝ) := by
              exact_mod_cast twice_card_edgeFinset_induce_union H hdisj_A
            have hE_A : (2 * (H.induce (A : Set V)).edgeFinset.card : ℝ) ≤ M * (A.card : ℝ) := by
              rw [show (2 * (H.induce (A : Set V)).edgeFinset.card : ℝ) =
                  ∑ a : (A : Set V), ((H.induce (A : Set V)).degree a : ℝ) by
                exact_mod_cast (H.induce (A : Set V)).sum_degrees_eq_twice_card_edges.symm]
              simpa [nsmul_eq_mul, card_coe_finset, mul_comm] using Finset.sum_le_card_nsmul
                Finset.univ _ M fun a _ ↦ (hdeg₁ a).le.trans (le_max_left _ _)
            have hE_cr : ∑ a ∈ A, ((H.neighborFinset a ∩ C' x).card : ℝ) ≤ M * (A.card : ℝ) := by
              simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul A _ M fun a ha ↦
                (Nat.cast_le.mpr (Finset.card_le_card
                  (Finset.inter_subset_inter_left hCsub'))).trans (hout₁ a ha)
            rw [Finset.card_union_of_disjoint hdisj_A, Nat.cast_add]; linarith
        · rw [show C_map x = C' x from Function.update_of_ne h _ C',
            show D_map x = D' x from Function.update_of_ne h _ D']
          exact ⟨hCsub'.trans Finset.sdiff_subset, hDsub'.trans Finset.sdiff_subset,
            hD1', hrat', hedge'⟩
  obtain ⟨C_map, D_map, hcov, hprop⟩ := hpack (Fintype.card V) Finset.univ Finset.card_univ
  obtain ⟨⟨p, γ⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun idx : ι ↦ (C_map idx).card + (D_map idx).card) ⟨(⟨0, hq_pos⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let C := C_map (p, γ); let D_set := D_map (p, γ)
  obtain ⟨-, -, hD1, hrat, hedge_C⟩ := hprop (p, γ)
  have hbucket_ge : (Fintype.card V : ℝ) ≤
      (q : ℝ) * (m : ℝ) * ((C.card : ℝ) + (D_set.card : ℝ)) := by
    have hcast : (Fintype.card V : ℝ) ≤ ((q * m : ℕ) : ℝ) * (((C.card + D_set.card : ℕ) : ℝ)) := by
      exact_mod_cast hcov.trans (by
        simpa [ι] using Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
          (fun idx : ι ↦ (C_map idx).card + (D_map idx).card) (C.card + D_set.card)
          fun idx _ ↦ hmax idx (Finset.mem_univ idx))
    rwa [Nat.cast_mul, Nat.cast_add] at hcast
  have hDγ_ge1 : 1 ≤ D γ := hD1 <| by
    by_contra h0
    have hCD0 : (C.card : ℝ) + (D_set.card : ℝ) = 0 := by
      exact_mod_cast (show C.card + D_set.card = 0 by dsimp only [C, D_set]; omega)
    rw [hCD0, mul_zero] at hbucket_ge
    linarith [(by exact_mod_cast hVpos : (0 : ℝ) < Fintype.card V)]
  have hC_lb : (5 * (q : ℝ) * (r : ℝ) * (t : ℝ) * ((m : ℝ) ^ 2))⁻¹ *
      y p.castSucc * (Fintype.card V : ℝ) ≤ (C.card : ℝ) := by
    have hCD_le : y p.castSucc * ((C.card : ℝ) + (D_set.card : ℝ)) ≤
        5 * (r : ℝ) * (t : ℝ) * (m : ℝ) * (C.card : ℝ) := by
      have hr2 : y p.castSucc * (D_set.card : ℝ) ≤ R * (C.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hrat hR_pos.le).trans_eq'
          (by dsimp [D_set]; field_simp [hR_pos.ne'])
      have h1le : y p.castSucc ≤ (r : ℝ) * (t : ℝ) * (m : ℝ) := (hy_lt _).le.trans
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast (by omega : 1 ≤ r)) (by exact_mod_cast (by omega : 1 ≤ t)))
          (by exact_mod_cast hm))
      dsimp [R] at hr2; nlinarith [Nat.cast_nonneg (α := ℝ) C.card]
    rw [mul_assoc, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hy_mul := mul_le_mul_of_nonneg_left hbucket_ge (hy_pos p.castSucc).le
    have hstep := mul_le_mul_of_nonneg_left hCD_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * (m : ℝ))
    linarith
  have hcomb : (20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * ((m : ℝ) ^ 2) * K)⁻¹ * y p.castSucc *
      (Fintype.card V : ℝ) = ((5 * (q : ℝ) * (r : ℝ) * (t : ℝ) * ((m : ℝ) ^ 2))⁻¹ *
        y p.castSucc * (Fintype.card V : ℝ)) / (4 * K) := by
    field_simp [hq_rpos.ne', hr_pos.ne', ht_pos.ne', hm_pos.ne',
      (show (0 : ℝ) < K by linarith).ne']; ring
  let H_C := (col.labelGraph γ).induce (C : Set V)
  by_cases hcase : y p.succ * D γ ≤ K
  · obtain ⟨S', hS'⟩ := H_C.exists_isNIndepSet_indepNum
    have hS_lb : (C.card : ℝ) / (4 * K) ≤ ((mapVal S').card : ℝ) := by
      have hind := indepNum_ge_of_card_edgeFinset_le (G := H_C) (c := 3 * K) (by linarith)
        (by rw [card_coe_finset]; rwa [max_eq_right hcase] at hedge_C)
      rw [card_coe_finset C] at hind; rw [Finset.card_map, hS'.2]
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)).trans hind
    refine ⟨γ, p, mapVal S', hDγ_ge1,
      hcomb ▸ (div_le_div_of_nonneg_right hC_lb (by linarith)).trans hS_lb, fun v ↦ ?_⟩
    rw [degree_induce_eq_zero_of_isIndepSet (isIndepSet_mapVal hS'.1) v, Nat.cast_zero]
    exact mul_pos (hy_pos _) (hD_pos γ)
  · push Not at hcase
    have hedge_le : (2 * H_C.edgeFinset.card : ℝ) ≤ (3 * (y p.succ * D γ)) * (C.card : ℝ) := by
      rwa [max_eq_left hcase.le] at hedge_C
    let P := fun v : (C : Set V) ↦ (H_C.degree v : ℝ) < 6 * (y p.succ * D γ)
    let S' : Finset (C : Set V) := Finset.univ.filter P
    let bad : Finset (C : Set V) := Finset.univ.filter (fun v ↦ ¬ P v)
    have hS'_card : (C.card : ℝ) / 2 ≤ (S'.card : ℝ) := by
      have hpos := mul_pos (hy_pos p.succ) (hD_pos γ)
      have h1 : (bad.card : ℝ) * (6 * (y p.succ * D γ)) ≤ ∑ v ∈ bad, (H_C.degree v : ℝ) := by
        simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum bad _ (6 * (y p.succ * D γ))
          fun v hv ↦ not_lt.mp (Finset.mem_filter.mp hv).2
      have h2 : ∑ v ∈ bad, (H_C.degree v : ℝ) ≤ (2 * H_C.edgeFinset.card : ℝ) := by
        exact_mod_cast (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
          H_C.sum_degrees_eq_twice_card_edges
      have hsum : (S'.card : ℝ) + (bad.card : ℝ) = (C.card : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not P (s := Finset.univ)).trans
          (by rw [Finset.card_univ, card_coe_finset])
      nlinarith
    obtain ⟨S'', hS''_card, hS''_deg⟩ := exists_induce_card_div_and_degree_lt
      (G := H_C.induce (S' : Set (C : Set V))) (d := 6 * (y p.succ * D γ))
      (mul_pos (by norm_num) (mul_pos (hy_pos _) (hD_pos γ))) (n := 6) (by omega)
      (fun v ↦ lt_of_le_of_lt (Nat.cast_le.mpr (degree_induce_le H_C S' v))
        (Finset.mem_filter.mp v.2).2)
    have hS_lb : (C.card : ℝ) / (4 * K) ≤ ((mapVal (mapVal S'')).card : ℝ) := by
      rw [Finset.card_map, Finset.card_map]; rw [card_coe_finset] at hS''_card
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
        (by linarith : (12 : ℝ) ≤ 4 * K)).trans (by linarith)
    refine ⟨γ, p, mapVal (mapVal S''), hDγ_ge1,
      hcomb ▸ (div_le_div_of_nonneg_right hC_lb (by linarith)).trans hS_lb, fun v ↦ ?_⟩
    obtain ⟨v', -, hdeg1⟩ := degree_induce_mapVal (G := col.labelGraph γ) (mapVal S'') v
    obtain ⟨v'', -, hdeg2⟩ := degree_induce_mapVal (G := H_C) S'' v'
    rw [hdeg1, hdeg2]; have hlt := hS''_deg v''
    rwa [show 6 * (y p.succ * D γ) / (6 : ℕ) = y p.succ * D γ by push_cast; ring] at hlt

end MulticolourSparsificationStep

end Papers.arxiv_2409_09397
