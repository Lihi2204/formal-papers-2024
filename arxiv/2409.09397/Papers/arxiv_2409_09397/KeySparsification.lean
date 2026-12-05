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

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Papers.arxiv_2409_09397.DfsEnumeration
public import Papers.arxiv_2409_09397.GraphLemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Key Sparsification Lemmas for Induced-Tree-Free Graphs

This module formalizes pairwise $y$-sparsity (`IsSparseTo`) and the two core sparsification lemmas
from Section 2 of Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`):
sparse-pair extraction via good DFS tree embeddings, and global sparsification via iterative
peeling, pigeonhole bucketing, Turán's bound, and min-cut local
degree halving.

## Main declarations

- `IsSparseTo`, `isSparseTo_def`, `isSparseTo_iff`, `IsSparseTo.mono_rate`,
  `IsSparseTo.subset_left`, `isSparseTo_empty_left`, `isSparseTo_empty_right`,
  `IsSparseTo.subset_right_div`
- `exists_sparse_pair_of_isInducedSubgraphFree`
- `exists_induce_sparse_of_isInducedSubgraphFree` (`\label{lem:key}`, with `0 < d` repair)
- `exists_counterexample_lem_key_d_zero`, `exists_nonvacuity_lem_key`
- Witnesses: `isSparseTo_pathGraph_three`, `not_isSparseTo_pathGraph_three`,
  `not_isSparseTo_top_fin_three`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`), Section 2
(lines 288–498): line 289 (`IsSparseTo`), `\label{lem:key1}` (lines 294–424), and `\label{lem:key}`
(lines 429–498).

## Formalization Notes

- `\label{lem:key}` (`paper.tex:429–436`): the literal statement omits `d > 0` while concluding
  that the extracted induced subgraph has maximum degree strictly less than `y_p d`. At `d = 0`
  on `G = ⊥ : SimpleGraph (Fin 1)` (`k = r = t = 2`, `T = pathGraph 2`, `y = ![1 / 2, 1 / 12]`),
  any subset meeting `(20 q r t k^t)⁻¹ y_0 |V| ≤ |S|` is nonempty and has degree `0 ≮ 0`
  (`exists_counterexample_lem_key_d_zero`). Adding `0 < d` repairs `\label{lem:key}` cleanly
  (`exists_induce_sparse_of_isInducedSubgraphFree`; see `exists_nonvacuity_lem_key` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Pairwise `y`-Sparsity -/

section Sparsity

/-- A vertex set `A` is **`y`-sparse** to `B` in `G` if every vertex of `A` has at most
`y * B.card` neighbors in `B`. -/
def IsSparseTo {V : Type*} (G : SimpleGraph V) (A B : Finset V) (y : ℝ) : Prop :=
  let _ := Classical.decRel G.Adj
  ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ y * (B.card : ℝ)

/-- Definitional expansion of `IsSparseTo`. -/
theorem isSparseTo_def {V : Type*} (G : SimpleGraph V) (A B : Finset V) (y : ℝ) :
    IsSparseTo G A B y =
      let _ := Classical.decRel G.Adj
      ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ y * (B.card : ℝ) := by rfl

/-- Decidable characterization of `IsSparseTo`. -/
@[simp, grind =]
theorem isSparseTo_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (y : ℝ) :
    IsSparseTo G A B y ↔ ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ y * (B.card : ℝ) := by
  simp only [IsSparseTo]
  exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
    rw [Finset.filter_congr_decidable B (G.Adj a) (Classical.decRel G.Adj a)]

/-- Monotonicity of `IsSparseTo` in the sparsity parameter `y`. -/
theorem IsSparseTo.mono_rate {V : Type*} {G : SimpleGraph V} {A B : Finset V} {y₁ y₂ : ℝ}
    (h : IsSparseTo G A B y₁) (hle : y₁ ≤ y₂) : IsSparseTo G A B y₂ := by
  classical rw [isSparseTo_iff] at h ⊢
  exact fun a ha ↦ (h a ha).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Passing to a subset on the left preserves `y`-sparsity. -/
theorem IsSparseTo.subset_left {V : Type*} {G : SimpleGraph V} {A A' B : Finset V} {y : ℝ}
    (h : IsSparseTo G A B y) (hsub : A' ⊆ A) : IsSparseTo G A' B y := by
  classical rw [isSparseTo_iff] at h ⊢; exact fun a ha ↦ h a (hsub ha)

/-- The empty set is `y`-sparse to any set. -/
theorem isSparseTo_empty_left {V : Type*} (G : SimpleGraph V) (B : Finset V) (y : ℝ) :
    IsSparseTo G ∅ B y := by classical simp

/-- Any set is `y`-sparse to the empty set. -/
theorem isSparseTo_empty_right {V : Type*} (G : SimpleGraph V) (A : Finset V) (y : ℝ) :
    IsSparseTo G A ∅ y := by classical simp

/-- **Sparsity preservation under subset shrinkage.** If `A` is `y`-sparse to `B`, `A' ⊆ A`,
`B' ⊆ B`, `0 ≤ y`, `0 < 1 - y`, and `(1 - y) * |B| ≤ |B'|`, then `A'` is
`y / (1 - y)`-sparse to `B'`. -/
theorem IsSparseTo.subset_right_div {V : Type*} {G : SimpleGraph V} {A A' B B' : Finset V}
    {y : ℝ} (h : IsSparseTo G A B y) (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hy0 : 0 ≤ y) (hy1 : 0 < 1 - y) (hcard : (1 - y) * (B.card : ℝ) ≤ (B'.card : ℝ)) :
    IsSparseTo G A' B' (y / (1 - y)) := by
  classical
  rw [isSparseTo_iff] at h ⊢; intro a ha
  have hfilt : ((B'.filter (G.Adj a)).card : ℝ) ≤ ((B.filter (G.Adj a)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hB)
  have hB_le : (B.card : ℝ) ≤ (B'.card : ℝ) / (1 - y) := (le_div_iff₀ hy1).mpr (by linarith)
  exact (hfilt.trans (h a (hA ha))).trans
    ((mul_le_mul_of_nonneg_left hB_le hy0).trans_eq (by ring))

private lemma one_div_step_div {t s : ℕ} (hs : s < t) (ht : 2 ≤ t) :
    (1 / (2 * (t : ℝ) - (s : ℝ))) / (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) =
      1 / (2 * (t : ℝ) - ((s + 1 : ℕ) : ℝ)) := by
  have hs' : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hs
  have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have : 2 * (t : ℝ) - (s : ℝ) ≠ 0 := by linarith
  have : 2 * (t : ℝ) - (s : ℝ) - 1 ≠ 0 := by linarith
  push_cast; rw [show 2 * (t : ℝ) - ((s : ℝ) + 1) = 2 * (t : ℝ) - (s : ℝ) - 1 by ring]; field_simp

end Sparsity

/-! ### 2. Auxiliary Finite-Graph Helpers -/

section GraphHelpers

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_coe_finset {α : Type*} (S : Finset α) [Fintype (S : Set α)] :
    Fintype.card (S : Set α) = S.card := by classical convert Fintype.card_coe S

private lemma isIndepSet_map_subtype {V : Type*} {G : SimpleGraph V} {A : Set V}
    {S : Finset A} (hS : (G.induce A).IsIndepSet (S : Set A)) :
    G.IsIndepSet ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨w, hw, rfl⟩ := hb
  exact hS hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj

private lemma degree_induce_eq_card_filter {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.1)).card := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (mem_neighborFinset _ v w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ let ⟨hwS, ha⟩ := Finset.mem_filter.mp hw
      ⟨⟨w, hwS⟩, (mem_neighborFinset _ v ⟨w, hwS⟩).mpr ha, rfl⟩)

private lemma degree_induce_le_of_subset {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S' S : Finset V} (hsub : S' ⊆ S) (v : (S' : Set V)) :
    (G.induce (S' : Set V)).degree v ≤ (G.induce (S : Set V)).degree ⟨v.1, hsub v.2⟩ := by
  simp only [degree_induce_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

private lemma degree_induce_map_subtype {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Set V} (B : Finset A)
    (v : ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)) :
    ∃ u : (B : Set A), u.1.1 = v.1 ∧
      (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).degree v =
        ((G.induce A).induce (B : Set A)).degree u := by
  obtain ⟨a, haB, hav⟩ := Finset.mem_map.mp v.2; have hav' : a.1 = v.1 := hav
  refine ⟨⟨a, haB⟩, hav', ?_⟩
  rw [degree_induce_eq_card_filter, degree_induce_eq_card_filter, Finset.filter_map,
    Finset.card_map]; congr 1; ext b; simp [hav']

private lemma degree_induce_eq_zero_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hI : G.IsIndepSet (S : Set V)) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = 0 := by
  rw [degree_induce_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ hw hadj ↦ hI v.2 hw hadj.ne hadj

private lemma degree_induce_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v ≤ G.degree v.1 := by
  rw [degree_induce_eq_card_filter, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun _ hw ↦ (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2

private lemma sum_card_filter_eq_twice_card_edges {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun v _ ↦ (degree_induce_eq_card_filter S v).symm

private lemma cliqueNum_induce_add_one_le_of_subset_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {v : V} {S : Set V} (hS : S ⊆ G.neighborSet v) :
    (G.induce S).cliqueNum + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  let K' : Finset V := insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_not : v ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    exact fun u _ huv ↦ G.loopless.irrefl v (huv ▸ hS u.2)
  have hK'_cl : G.IsClique (K' : Set V) := fun a ha b hb hab ↦ by
    simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
    · exact absurd rfl hab
    · exact hS w.2
    · exact (hS u.2).symm
    · exact hK.1 hu hw (fun h ↦ hab (congrArg Subtype.val h))
  exact (by rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hK.2] :
    K'.card = (G.induce S).cliqueNum + 1) ▸ hK'_cl.card_le_cliqueNum

private lemma sum_card_filter_adj_comm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [adj_comm]

private lemma sum_card_filter_adj_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    ∑ v ∈ A ∪ B, ((A ∪ B).filter (G.Adj v)).card =
      (∑ a ∈ A, (A.filter (G.Adj a)).card) + 2 * (∑ a ∈ A, (B.filter (G.Adj a)).card) +
      (∑ b ∈ B, (B.filter (G.Adj b)).card) := by
  have hsp : ∀ v, ((A ∪ B).filter (G.Adj v)).card =
      (A.filter (G.Adj v)).card + (B.filter (G.Adj v)).card := fun v ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hsp]; rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_card_filter_adj_comm B A]; ring

private lemma antitone_of_step_div {q t : ℕ} (ht : 2 ≤ t) {y : Fin (q + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin q, y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    {i j : Fin (q + 1)} (hij : i ≤ j) : y j ≤ y i := by
  suffices h : ∀ (n : ℕ) (a b : Fin (q + 1)), b.val = a.val + n → y b ≤ y a from
    h (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
  intro n; induction n with
  | zero => intro a b hab; rw [show b = a from Fin.ext (by omega)]
  | succ m ih =>
    intro a b hab; let c : Fin q := ⟨a.val + m, by omega⟩
    have ht1 : (1 : ℝ) ≤ 3 * (t : ℝ) := by linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
    rw [show b = c.succ from Fin.ext (by dsimp [c]; omega)]
    exact ((hy_dec c).trans (div_le_self (hy_mem c.castSucc).1.le ht1)).trans (ih a c.castSucc rfl)

end GraphHelpers

/-! ### 3. Key Lemma 1 -/

section KeyLemmaOne

private def prefixImg {W V : Type*} [DecidableEq V] {T : SimpleGraph W} {t : ℕ}
    {σ : Fin t ≃ W} {G : SimpleGraph V} {s : ℕ} (hst : s ≤ t)
    (emb : T.induce (dfsPrefix σ s) ↪g G) : Finset V :=
  (Finset.univ : Finset (Fin s)).image fun i ↦
    emb ⟨σ ⟨i.val, lt_of_lt_of_le i.isLt hst⟩, apply_mem_dfsPrefix_iff.mpr i.isLt⟩

private lemma mem_prefixImg_iff {W V : Type*} [DecidableEq V] {T : SimpleGraph W} {t : ℕ}
    {σ : Fin t ≃ W} {G : SimpleGraph V} {s : ℕ} (hst : s ≤ t)
    (emb : T.induce (dfsPrefix σ s) ↪g G) (v : V) :
    v ∈ prefixImg hst emb ↔ ∃ u : dfsPrefix σ s, emb u = v := by
  simp only [prefixImg, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨⟨w, hw⟩, h⟩ ↦ ⟨⟨(σ.symm w).val, mem_dfsPrefix_iff.mp hw⟩, ?_⟩⟩
  rw [← h]; congr 1; exact Subtype.ext (by simp)

private lemma card_prefixImg {W V : Type*} [DecidableEq V] {T : SimpleGraph W} {t : ℕ}
    {σ : Fin t ≃ W} {G : SimpleGraph V} {s : ℕ} (hst : s ≤ t)
    (emb : T.induce (dfsPrefix σ s) ↪g G) : (prefixImg hst emb).card = s := by
  rw [prefixImg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin t ↦ x.val)
    (σ.injective (congrArg (fun u : dfsPrefix σ s ↦ u.1) (emb.injective h))))

private lemma exists_extendEmb {W V : Type*} [DecidableEq V] {T : SimpleGraph W}
    (hT : T.IsTree) {t : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ)
    {G : SimpleGraph V} {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (emb : T.induce (dfsPrefix σ s) ↪g G) (x : V)
    (hxU : x ∉ prefixImg (by omega : s ≤ t) emb)
    (hpMem : hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) ∈ dfsPrefix σ s)
    (hx_adj : G.Adj x (emb ⟨hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩), hpMem⟩))
    (hx_uniq : ∀ u ∈ prefixImg (by omega : s ≤ t) emb, G.Adj x u →
      u = emb ⟨hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩), hpMem⟩) :
    ∃ emb' : T.induce (dfsPrefix σ (s + 1)) ↪g G,
      (∀ hmem, emb' ⟨σ ⟨s, hst⟩, hmem⟩ = x) ∧
      (∀ w (hw : w ∈ dfsPrefix σ s) (hw' : w ∈ dfsPrefix σ (s + 1)), emb' ⟨w, hw'⟩ = emb ⟨w, hw⟩) ∧
      prefixImg (by omega : s + 1 ≤ t) emb' = insert x (prefixImg (by omega : s ≤ t) emb) := by
  classical
  let ρ := σ ⟨0, by omega⟩; let curr := σ ⟨s, hst⟩; let pVert := hT.treeParent ρ curr
  have hne_root : curr ≠ ρ := fun h ↦ by
    have := congrArg Fin.val (σ.injective h); dsimp [curr, ρ] at this; omega
  have hprev : ∀ u : dfsPrefix σ (s + 1), u.1 ≠ curr → u.1 ∈ dfsPrefix σ s := fun u hne ↦ by
    have hu := mem_dfsPrefix_iff.mp u.2; rw [mem_dfsPrefix_iff]
    have : (σ.symm u.1).val ≠ s := fun heq ↦
      hne (by simpa [curr] using congrArg σ (Fin.ext heq : σ.symm u.1 = ⟨s, hst⟩))
    omega
  let f : dfsPrefix σ (s + 1) → V := fun u ↦ if h : u.1 = curr then x else emb ⟨u.1, hprev u h⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab; split_ifs at hab with ha hb hb
    · exact Subtype.ext (ha.trans hb.symm)
    · exact False.elim (hxU ((mem_prefixImg_iff _ emb x).mpr ⟨_, hab.symm⟩))
    · exact False.elim (hxU ((mem_prefixImg_iff _ emb x).mpr ⟨_, hab⟩))
    · exact Subtype.ext (congrArg (fun u : dfsPrefix σ s ↦ u.1) (emb.injective hab))
  have hT_adj : ∀ w ∈ dfsPrefix σ s, T.Adj curr w ↔ w = pVert := fun w hw ↦
    ⟨fun hadj ↦ let ⟨_, _, hu⟩ := hσ.existsUnique_adj_mem_dfsPrefix hs1 hst
      (hu w ⟨hw, hadj⟩).trans (hu pVert ⟨hpMem, (hT.adj_treeParent hne_root).symm⟩).symm,
     fun h ↦ h ▸ (hT.adj_treeParent hne_root).symm⟩
  have hpair : ∀ (b : dfsPrefix σ (s + 1)) (hb : b.1 ≠ curr),
      G.Adj x (emb ⟨b.1, hprev b hb⟩) ↔ T.Adj curr b.1 := fun b hb ↦ by
    rw [hT_adj b.1 (hprev b hb)]
    exact ⟨fun ha ↦ congrArg (fun u : dfsPrefix σ s ↦ u.1)
        (emb.injective (hx_uniq _ ((mem_prefixImg_iff _ emb _).mpr ⟨_, rfl⟩) ha)),
      fun hbp ↦ by
        rwa [show (⟨b.1, hprev b hb⟩ : dfsPrefix σ s) = ⟨pVert, hpMem⟩ from Subtype.ext hbp]⟩
  let emb' : T.induce (dfsPrefix σ (s + 1)) ↪g G := ⟨⟨f, hf_inj⟩, fun {a b} ↦ by
    simp only [Function.Embedding.coeFn_mk, induce_adj, f]; split_ifs with ha hb hb
    · simp [ha, hb]
    · rw [ha]; exact hpair b hb
    · rw [hb, adj_comm, adj_comm (G := T)]; exact hpair a ha
    · exact emb.map_rel_iff⟩
  have hcurr : ∀ hmem, emb' ⟨curr, hmem⟩ = x := fun _ ↦ by
    change (if h : curr = curr then x else _) = x; simp
  have hold : ∀ w (hw : w ∈ dfsPrefix σ s) (hw' : w ∈ dfsPrefix σ (s + 1)),
      emb' ⟨w, hw'⟩ = emb ⟨w, hw⟩ := fun w hw _ ↦ by
    have hne : w ≠ curr := fun h ↦ by have := mem_dfsPrefix_iff.mp (h ▸ hw); simp [curr] at this
    change (if h : w = curr then x else emb ⟨w, _⟩) = emb ⟨w, hw⟩; simp [hne]
  refine ⟨emb', hcurr, hold, ?_⟩
  ext v; simp only [mem_prefixImg_iff, Finset.mem_insert]
  exact ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ h ▸ if hwc : w = curr then Or.inl (hwc ▸ hcurr _)
      else Or.inr ⟨⟨w, hprev ⟨w, hw⟩ hwc⟩, (hold w _ hw).symm⟩,
    fun h ↦ h.elim (fun hv ↦ ⟨⟨curr, apply_mem_dfsPrefix_iff.mpr (by simp)⟩, hv ▸ hcurr _⟩)
      fun ⟨⟨w, hw⟩, hv⟩ ↦ ⟨⟨w, mem_dfsPrefix_iff.mpr (by have := mem_dfsPrefix_iff.mp hw; omega)⟩,
        hv ▸ hold w hw _⟩⟩

private structure GoodCopy {W V : Type*} [DecidableEq V] {T : SimpleGraph W} (hT : T.IsTree)
    {t : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) (y : Fin ((k - 1) * (r - 1) + 1) → ℝ) (d s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) where
  emb : T.induce (dfsPrefix σ s) ↪g G
  A : ℕ → Finset V
  p : ℕ → Fin ((k - 1) * (r - 1))
  disj_U : ∀ i, i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r →
    Disjoint (A i) (prefixImg hst emb)
  disj_A : ∀ h i, h < i → i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r →
    Disjoint (A h) (A i)
  adj_spec : ∀ i, i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r → ∀ a ∈ A i,
    G.Adj a (emb ⟨activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) i,
      hσ.activePathVert_mem_dfsPrefix hs1 hst i⟩) ∧
    ∀ u ∈ prefixImg hst emb, G.Adj a u →
      u = emb ⟨activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) i,
        hσ.activePathVert_mem_dfsPrefix hs1 hst i⟩
  p_bound : ∀ i, i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r - 1 →
    (p i).val + 1 ≤ (k - 1) * (i + 1)
  card_ge : ∀ i, i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r - 1 →
    (1 - (s : ℝ) / (2 * (t : ℝ))) * y (p i).castSucc * (d : ℝ) ≤ ((A i).card : ℝ)
  deg_lt : ∀ i, i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r - 1 →
    ∀ a : (A i : Set V), ((G.induce (A i : Set V)).degree a : ℝ) < y (p i).succ * (d : ℝ)
  leaf_spec : r - 1 ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) →
    G.IsIndepSet ((A (r - 1)) : Set V) ∧ t - s ≤ (A (r - 1)).card
  sparse_pair : ∀ h i, h < i → i ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) → i < r →
    IsSparseTo G (A i) (A h) (1 / (2 * (t : ℝ) - (s : ℝ)))

private lemma goodCopy_base {W V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} (hT : T.IsTree) {t : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t)
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ} (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hω : G.cliqueNum ≤ k) {d : ℕ} (hd_pos : 0 < d) (hdeg_ex : ∃ v : V, G.degree v = d) :
    Nonempty (GoodCopy hT hσ G k r y d 1 le_rfl (by omega)) := by
  classical
  obtain ⟨v, hv_deg⟩ := hdeg_ex; let ρ := σ ⟨0, by omega⟩; let D : Set V := G.neighborSet v
  have hωD : (G.induce D).cliqueNum ≤ k - 1 :=
    have := cliqueNum_induce_add_one_le_of_subset_neighborSet (G := G) (v := v) (S := D)
      Set.Subset.rfl
    by omega
  have hq_ge : k - 1 ≤ (k - 1) * (r - 1) := Nat.le_mul_of_pos_right _ (by omega)
  let n : Fin ((k - 1) + 1) → ℝ := fun i ↦ y ⟨i.val, by omega⟩ * (d : ℝ)
  have hn0 : n 0 ≤ (Fintype.card D : ℝ) := by
    rw [G.card_neighborSet_eq_degree, hv_deg]; simp only [n, Fin.val_zero]
    nlinarith [(hy_mem ⟨0, by omega⟩).2, Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨p₀, S₀, hS₀_card, hS₀_deg⟩ :=
    exists_induce_card_ge_and_degree_lt_real (G := G.induce D) (k := k - 1) (n := n)
      (by omega) hωD (fun _ ↦ mul_pos (hy_mem _).1 (by exact_mod_cast hd_pos)) hn0
  let A₀ : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA₀_sub : ∀ a ∈ A₀, G.Adj v a := fun _ ha ↦ let ⟨u, _, h⟩ := Finset.mem_map.mp ha; h ▸ u.2
  have hpref1 : ∀ u : dfsPrefix σ 1, u.1 = ρ := fun u ↦ by
    have hu := mem_dfsPrefix_iff.mp u.2
    simpa [ρ] using congrArg σ (Fin.ext (by dsimp; omega) : σ.symm u.1 = ⟨0, by omega⟩)
  let emb₀ : T.induce (dfsPrefix σ 1) ↪g G :=
    ⟨⟨fun _ ↦ v, fun a b _ ↦ Subtype.ext ((hpref1 a).trans (hpref1 b).symm)⟩, fun {a b} ↦ by
      change G.Adj v v ↔ T.Adj a.1 b.1; rw [(hpref1 a).trans (hpref1 b).symm]; simp⟩
  have hU₀ : prefixImg (by omega : 1 ≤ t) emb₀ = {v} := by
    ext u; simp only [mem_prefixImg_iff, Finset.mem_singleton, emb₀]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨ρ, apply_mem_dfsPrefix_iff.mpr (by simp)⟩, h.symm⟩⟩
  have hdist0 : T.dist (σ ⟨0, by omega⟩) (σ ⟨1 - 1, by omega⟩) = 0 := by simp
  let p_idx : Fin ((k - 1) * (r - 1)) := ⟨p₀.val, by omega⟩
  refine ⟨⟨emb₀, fun _ ↦ A₀, fun _ ↦ p_idx, ?_, fun _ _ _ _ _ ↦ by omega, ?_, ?_, ?_, ?_,
    fun _ ↦ by omega, fun _ _ _ _ _ ↦ by omega⟩⟩
  · intro _ _ _; rw [hU₀, Finset.disjoint_singleton_right]
    exact fun hvA ↦ G.loopless.irrefl v (hA₀_sub v hvA)
  · intro i hi _ a ha; obtain rfl : i = 0 := by omega
    rw [show emb₀ ⟨activePathVert hT _ _ 0, _⟩ = v from rfl, hU₀]
    exact ⟨(hA₀_sub a ha).symm, fun _ hu _ ↦ Finset.mem_singleton.mp hu⟩
  · intro i hi _; obtain rfl : i = 0 := by omega
    dsimp [p_idx]; have := p₀.isLt; omega
  · intro _ _ _
    have : 1 - ((1 : ℕ) : ℝ) / (2 * (t : ℝ)) ≤ 1 := by
      rw [Nat.cast_one]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * (t : ℝ))]
    have : 0 ≤ y p_idx.castSucc * (d : ℝ) := mul_nonneg (hy_mem _).1.le (Nat.cast_nonneg _)
    have : y p_idx.castSucc * (d : ℝ) ≤ (A₀.card : ℝ) := by simpa [A₀, n, p_idx] using hS₀_card
    nlinarith
  · intro _ _ _ a; obtain ⟨u, _, h⟩ := degree_induce_map_subtype (G := G) S₀ a; exact h ▸ hS₀_deg u

private lemma goodCopy_step {W V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} (hT : T.IsTree) {t : ℕ} {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ)
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hecc : T.eccent (σ ⟨0, by omega⟩) ≤ (r : ℕ∞)) {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hω : G.cliqueNum ≤ k) {d : ℕ} (hdeg_le : ∀ v : V, G.degree v ≤ d)
    (hd : 6 * (t : ℝ) / y ⟨(k - 1) * (r - 1) - 1, by
      have : 1 ≤ (k - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega); omega⟩ ≤ (d : ℝ))
    (hno : ¬∃ (p : Fin ((k - 1) * (r - 1))) (A B : Finset V), Disjoint A B ∧
      y p.castSucc * (d : ℝ) / 2 ≤ (A.card : ℝ) ∧ (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) ∧
      (∀ v : (A : Set V), ((G.induce (A : Set V)).degree v : ℝ) < y p.succ * (d : ℝ)) ∧
      ∀ a ∈ A, ((G.neighborFinset a \ (A ∪ B)).card : ℝ) <
        max (y p.succ * (d : ℝ)) ((k : ℝ) ^ t))
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t) (gc : GoodCopy hT hσ G k r y d s hs1 (by omega)) :
    Nonempty (GoodCopy hT hσ G k r y d (s + 1) (by omega) hst) := by
  classical
  let q := (k - 1) * (r - 1); have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  let ρ := σ ⟨0, by omega⟩; let u_prev := σ ⟨s - 1, by omega⟩; let u_curr := σ ⟨s, hst⟩
  let j := T.dist (σ ⟨0, by omega⟩) (hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩))
  obtain ⟨hj_le, hp_eq, hdist_curr, hpath_eq, hpath_last⟩ := hσ.activePathVert_step hs1 hst
  have hj_le' : j ≤ T.dist (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) := hj_le
  have hidx_s : (⟨s + 1 - 1, by omega⟩ : Fin t) = ⟨s, hst⟩ := Fin.ext (by simp)
  have hdist_s1 : T.dist (σ ⟨0, by omega⟩) (σ ⟨s + 1 - 1, by omega⟩) = j + 1 :=
    hidx_s ▸ hdist_curr
  have hj_lt_r : j < r := hσ.parent_idx_lt_of_eccent_le hs1 hst hecc
  have hpMem : hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) ∈ dfsPrefix σ s :=
    hp_eq ▸ hσ.activePathVert_mem_dfsPrefix hs1 (by omega) j
  have hs_lt_t : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h2ts_pos : (0 : ℝ) < 2 * (t : ℝ) - (s : ℝ) := by linarith
  have hy_rate_pos : (0 : ℝ) < 1 / (2 * (t : ℝ) - (s : ℝ)) := by positivity
  have hy_rate_lt1 : 0 < 1 - 1 / (2 * (t : ℝ) - (s : ℝ)) := by
    linarith [(div_lt_one h2ts_pos).mpr (by linarith : (1 : ℝ) < 2 * (t : ℝ) - (s : ℝ))]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    have hq1 := hy_mem ⟨q - 1, by omega⟩
    linarith [(le_div_iff₀ hq1.1).mpr (by nlinarith : 6 * (t : ℝ) * y ⟨q - 1, by omega⟩ ≤ 6 * t)]
  have hshrink_lt : ∀ (x : V) (_ : x ∈ gc.A j) (i : ℕ) (_ : i < j),
      (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A i).card : ℝ) ≤
        (((gc.A i).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card : ℝ) := fun x hx i hij ↦ by
    have hx_not : x ∉ gc.A i := Finset.disjoint_right.mp (gc.disj_A i j hij hj_le' hj_lt_r) hx
    have hA'_eq : ((gc.A i).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z) =
        (gc.A i).filter fun z ↦ ¬G.Adj x z := by
      ext z; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hz, _, hn⟩ ↦ ⟨hz, hn⟩, fun ⟨hz, hn⟩ ↦ ⟨hz, fun h ↦ hx_not (h ▸ hz), hn⟩⟩
    have hsumR : (((gc.A i).filter (G.Adj x)).card : ℝ) +
        (((gc.A i).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card : ℝ) = ((gc.A i).card : ℝ) := by
      rw [hA'_eq]; exact_mod_cast card_filter_add_not (gc.A i) (G.Adj x)
    linarith [(isSparseTo_iff G _ _ _).mp (gc.sparse_pair i j hij hj_le' hj_lt_r) x hx]
  have hshrink_card_lt : ∀ (x : V) (_ : x ∈ gc.A j) (i : ℕ) (_ : i < j),
      (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y (gc.p i).castSucc * (d : ℝ) ≤
        (((gc.A i).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card : ℝ) := fun x hx i hij ↦ by
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have h20 : 2 * (t : ℝ) - (s : ℝ) ≠ 0 := h2ts_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left (gc.card_ge i (by omega) (by omega)) hy_rate_lt1.le
    have : (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y (gc.p i).castSucc * (d : ℝ) =
        (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) *
          ((1 - (s : ℝ) / (2 * (t : ℝ))) * y (gc.p i).castSucc * (d : ℝ)) := by
      push_cast; field_simp; ring
    linarith [hshrink_lt x hx i hij]
  let U : Finset V := prefixImg (by omega : s ≤ t) gc.emb
  obtain ⟨x, hx, A_next, p_next, hleaf_top, hbelow⟩ :
      ∃ (x : V) (_ : x ∈ gc.A j) (A_next : Finset V) (p_next : Fin q),
        (j = r - 1 → G.IsIndepSet (((gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z) : Set V) ∧
          t - (s + 1) ≤ ((gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card) ∧
        (j < r - 1 →
          (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * (d : ℝ) ≤
            (((gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card : ℝ) ∧
          (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A j).card : ℝ) ≤
            (((gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z).card : ℝ) ∧
          (∀ c ∈ A_next, G.Adj x c ∧ c ∉ U ∧ ∀ u ∈ U, ¬G.Adj c u) ∧
          (∀ i ≤ j, Disjoint (gc.A i) A_next) ∧
          (∀ i ≤ j, IsSparseTo G A_next (gc.A i) (1 / (2 * (t : ℝ) - (s : ℝ)))) ∧
          (j = r - 2 → G.IsIndepSet (A_next : Set V) ∧ t - (s + 1) ≤ A_next.card) ∧
          (j < r - 2 → p_next.val + 1 ≤ (k - 1) * (j + 2) ∧
            (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y p_next.castSucc * (d : ℝ) ≤
              (A_next.card : ℝ) ∧
            ∀ a : (A_next : Set V),
              ((G.induce (A_next : Set V)).degree a : ℝ) < y p_next.succ * (d : ℝ))) := by
    by_cases hj_top : j = r - 1
    · have hleaf := gc.leaf_spec (by omega)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hj_top]; omega : 0 < (gc.A j).card)
      refine ⟨x, hx, ∅, gc.p 0, fun _ ↦ ⟨hleaf.1.mono (hj_top ▸ Finset.filter_subset _ _), ?_⟩,
        fun h ↦ by omega⟩
      have hA'_eq : ((gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z) = (gc.A j).erase x := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hzx, _⟩ ↦ ⟨hzx, hz⟩,
          fun ⟨hzx, hz⟩ ↦ ⟨hz, hzx, fun ha ↦ hleaf.1 (hj_top ▸ hx) (hj_top ▸ hz) hzx.symm ha⟩⟩
      rw [hA'_eq, Finset.card_erase_of_mem hx, hj_top]; omega
    · have hj_lt_r1 : j < r - 1 := by omega
      let B_U : Finset V := Finset.univ.filter fun v ↦ v ∈ U ∨ ∃ u ∈ U, G.Adj v u
      let B_i : ℕ → Finset V := fun i ↦ Finset.univ.filter fun v ↦
        (1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A i).card : ℝ) < (((gc.A i).filter (G.Adj v)).card : ℝ)
      let B_raw := B_U ∪ (Finset.range (j + 1)).biUnion B_i; let B := B_raw \ gc.A j
      have hAj_card : y (gc.p j).castSucc * (d : ℝ) / 2 ≤ ((gc.A j).card : ℝ) := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (s : ℝ) / (2 * (t : ℝ)) := by
          rw [show (1 / 2 : ℝ) = 1 - (t : ℝ) / (2 * (t : ℝ)) by field_simp; ring]
          linarith [div_le_div_of_nonneg_right hs_lt_t.le (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ))]
        linarith [gc.card_ge j hj_le' hj_lt_r1, mul_le_mul_of_nonneg_right hhalf
          (mul_nonneg (hy_mem (gc.p j).castSucc).1.le (Nat.cast_nonneg (α := ℝ) d))]
      have hBU_card : (B_U.card : ℝ) ≤ (s : ℝ) * ((d : ℝ) + 1) := by
        have hsub : B_U ⊆ U.biUnion fun u ↦ insert u (G.neighborFinset u) := fun v hv ↦ by
          rw [Finset.mem_biUnion]
          exact (Finset.mem_filter.mp hv).2.elim (fun hvU ↦ ⟨v, hvU, Finset.mem_insert_self v _⟩)
            fun ⟨u, huU, ha⟩ ↦
              ⟨u, huU, Finset.mem_insert_of_mem ((mem_neighborFinset G u v).mpr ha.symm)⟩
        exact_mod_cast (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum (g := fun _ ↦ d + 1) fun u _ ↦ by
            rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
              card_neighborFinset_eq_degree]
            exact Nat.add_le_add_right (hdeg_le u) 1).trans
            (by rw [Finset.sum_const, smul_eq_mul, card_prefixImg])
      have hBi_card : ∀ i ≤ j, ((B_i i).card : ℝ) ≤ (2 * (t : ℝ) - (s : ℝ)) * (d : ℝ) := by
        intro i hij
        have hAi_pos : (0 : ℝ) < ((gc.A i).card : ℝ) := by
          have h1s : 0 < 1 - (s : ℝ) / (2 * (t : ℝ)) := by
            rw [sub_pos, div_lt_one (by positivity)]; linarith
          linarith [gc.card_ge i (by omega) (by omega),
            mul_pos (mul_pos h1s (hy_mem (gc.p i).castSucc).1) (by linarith : (0 : ℝ) < (d : ℝ))]
        have hsum_ge : ((B_i i).card : ℝ) * ((1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A i).card : ℝ)) ≤
            ∑ v ∈ B_i i, (((gc.A i).filter (G.Adj v)).card : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
        have hsum_le : ∑ v ∈ B_i i, (((gc.A i).filter (G.Adj v)).card : ℝ) ≤
            ((gc.A i).card : ℝ) * (d : ℝ) := by
          have h1 : ∑ v ∈ B_i i, ((gc.A i).filter (G.Adj v)).card ≤ ∑ a ∈ gc.A i, G.degree a := by
            refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans ?_
            rw [sum_card_filter_adj_comm Finset.univ (gc.A i)]
            exact le_of_eq (Finset.sum_congr rfl fun a _ ↦ by
              rw [← card_neighborFinset_eq_degree]; congr 1; ext v; simp [mem_neighborFinset])
          exact_mod_cast h1.trans ((Finset.sum_le_sum fun a _ ↦ hdeg_le a).trans (by simp))
        have hdiv : ((B_i i).card : ℝ) / (2 * (t : ℝ) - (s : ℝ)) ≤ (d : ℝ) :=
          le_of_mul_le_mul_right (by linarith [hsum_ge.trans hsum_le,
            show ((B_i i).card : ℝ) / (2 * (t : ℝ) - (s : ℝ)) * ((gc.A i).card : ℝ) =
              ((B_i i).card : ℝ) * ((1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A i).card : ℝ)) by ring])
            hAi_pos
        rwa [div_le_iff₀ h2ts_pos, mul_comm] at hdiv
      have hB_card : (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) := by
        have h1R : (B.card : ℝ) ≤
            (B_U.card : ℝ) + ∑ i ∈ Finset.range (j + 1), ((B_i i).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
        have hsum_Bi : ∑ i ∈ Finset.range (j + 1), ((B_i i).card : ℝ) ≤
            ((j + 1 : ℕ) : ℝ) * ((2 * (t : ℝ) - (s : ℝ)) * (d : ℝ)) :=
          (Finset.sum_le_sum (g := fun _ ↦ (2 * (t : ℝ) - (s : ℝ)) * (d : ℝ)) fun i hi ↦
            hBi_card i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
          have hc : ((j + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j + 1 ≤ r - 1)
          rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hc
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hBi_tot := (mul_le_mul_of_nonneg_right hj1_le (by positivity :
            0 ≤ (2 * (t : ℝ) - (s : ℝ)) * (d : ℝ))).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) s] :
            (2 * (t : ℝ) - (s : ℝ)) * (d : ℝ) ≤ 2 * (t : ℝ) * (d : ℝ)) (by linarith))
        nlinarith
      obtain ⟨x, hx, hx_out⟩ : ∃ x ∈ gc.A j, max (y (gc.p j).succ * (d : ℝ)) ((k : ℝ) ^ t) ≤
          ((G.neighborFinset x \ (gc.A j ∪ B)).card : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hno ⟨gc.p j, gc.A j, B, Finset.disjoint_sdiff, hAj_card, hB_card,
          gc.deg_lt j hj_le' hj_lt_r1, hlt⟩
      let C := G.neighborFinset x \ (gc.A j ∪ B)
      have hC_not_Braw : ∀ c ∈ C, c ∉ B_raw := fun c hc h ↦ by
        have hnot := (Finset.mem_sdiff.mp hc).2
        rw [show gc.A j ∪ B = gc.A j ∪ B_raw from Finset.union_sdiff_self_eq_union] at hnot
        exact hnot (Finset.mem_union_right _ h)
      have hC_adj_x : ∀ c ∈ C, G.Adj x c := fun c hc ↦
        (mem_neighborFinset G x c).mp (Finset.mem_sdiff.mp hc).1
      have hC_not_U : ∀ c ∈ C, c ∉ U ∧ ∀ u ∈ U, ¬G.Adj c u := fun c hc ↦ by
        simpa only [B_U, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
          not_and] using show c ∉ B_U from fun h ↦ hC_not_Braw c hc (Finset.mem_union_left _ h)
      have hC_sparse : ∀ i ≤ j, IsSparseTo G C (gc.A i) (1 / (2 * (t : ℝ) - (s : ℝ))) :=
        fun i hij ↦ (isSparseTo_iff G _ _ _).mpr fun c hc ↦ by
          simpa only [B_i, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
            show c ∉ B_i i from fun h ↦ hC_not_Braw c hc <| Finset.mem_union_right _ <|
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), h⟩
      have hC_disj_Ai : ∀ i ≤ j, Disjoint (gc.A i) C := fun i hij ↦
        Finset.disjoint_left.mpr fun a ha haC ↦
          (hC_not_U a haC).2 _ ((mem_prefixImg_iff _ gc.emb _).mpr ⟨_, rfl⟩)
            (gc.adj_spec i (by omega) (by omega) a ha).1
      let Aj' := (gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z
      have hAj'_step : ((gc.A j).card : ℝ) - y (gc.p j).castSucc * (d : ℝ) / (2 * (t : ℝ)) ≤
          (Aj'.card : ℝ) := by
        have hpart := card_filter_add_not (gc.A j) (fun z ↦ z = x ∨ G.Adj x z)
        have hpos_eq : (gc.A j).filter (fun z ↦ z = x ∨ G.Adj x z) =
            insert x ((gc.A j).filter (G.Adj x)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hz, h⟩ ↦ h.elim Or.inl fun ha ↦ Or.inr ⟨hz, ha⟩,
            fun h ↦ h.elim (fun hzx ↦ ⟨hzx ▸ hx, Or.inl hzx⟩) fun ⟨hz, ha⟩ ↦ ⟨hz, Or.inr ha⟩⟩
        rw [show (gc.A j).filter (fun z ↦ ¬(z = x ∨ G.Adj x z)) = Aj' by ext z; simp [Aj', not_or],
          hpos_eq, Finset.card_insert_of_notMem (by simp),
          ← degree_induce_eq_card_filter (gc.A j) ⟨x, hx⟩] at hpart
        have hpartR : ((G.induce (gc.A j : Set V)).degree ⟨x, hx⟩ : ℝ) + 1 + (Aj'.card : ℝ) =
            ((gc.A j).card : ℝ) := by exact_mod_cast hpart
        have hy_step : y (gc.p j).succ * (d : ℝ) ≤
            y (gc.p j).castSucc * (d : ℝ) / (3 * (t : ℝ)) := by
          have := mul_le_mul_of_nonneg_right (hy_dec (gc.p j)) (Nat.cast_nonneg (α := ℝ) d)
          linarith [show (y (gc.p j).castSucc / (3 * (t : ℝ))) * (d : ℝ) =
            y (gc.p j).castSucc * (d : ℝ) / (3 * (t : ℝ)) by ring]
        have hone_le : (1 : ℝ) ≤ y (gc.p j).castSucc * (d : ℝ) / (6 * (t : ℝ)) := by
          have hy_mono := antitone_of_step_div ht hy_mem hy_dec
            (show (gc.p j).castSucc ≤ ⟨q - 1, by omega⟩ by change (gc.p j).val ≤ q - 1; omega)
          have h6t : 6 * (t : ℝ) ≤ y ⟨q - 1, by omega⟩ * (d : ℝ) := by
            linarith [(div_le_iff₀ (hy_mem ⟨q - 1, by omega⟩).1).mp hd]
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (t : ℝ))]
          linarith [h6t.trans (mul_le_mul_of_nonneg_right hy_mono (Nat.cast_nonneg d))]
        have ht0 : (t : ℝ) ≠ 0 := by positivity
        linarith [gc.deg_lt j hj_le' hj_lt_r1 ⟨x, hx⟩,
          show y (gc.p j).castSucc * (d : ℝ) / (3 * (t : ℝ)) +
            y (gc.p j).castSucc * (d : ℝ) / (6 * (t : ℝ)) =
            y (gc.p j).castSucc * (d : ℝ) / (2 * (t : ℝ)) by field_simp; ring]
      have hAj'_card : (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * (d : ℝ) ≤
          (Aj'.card : ℝ) := by
        have ht0 : (t : ℝ) ≠ 0 := by positivity
        linarith [gc.card_ge j hj_le' hj_lt_r1,
          show (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * (d : ℝ) =
            (1 - (s : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * (d : ℝ) -
              y (gc.p j).castSucc * (d : ℝ) / (2 * (t : ℝ)) by push_cast; field_simp; ring]
      have hAj'_shrink : (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A j).card : ℝ) ≤
          (Aj'.card : ℝ) := by
        have hdiv : y (gc.p j).castSucc * (d : ℝ) / (2 * (t : ℝ)) ≤
            ((gc.A j).card : ℝ) / (2 * (t : ℝ) - (s : ℝ)) := by
          rw [le_div_iff₀ h2ts_pos]; have ht0 : (t : ℝ) ≠ 0 := by positivity
          linarith [gc.card_ge j hj_le' hj_lt_r1,
            show y (gc.p j).castSucc * (d : ℝ) / (2 * (t : ℝ)) * (2 * (t : ℝ) - (s : ℝ)) =
              (1 - (s : ℝ) / (2 * (t : ℝ))) * y (gc.p j).castSucc * (d : ℝ) by field_simp]
        linarith [show (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A j).card : ℝ) =
          ((gc.A j).card : ℝ) - ((gc.A j).card : ℝ) / (2 * (t : ℝ) - (s : ℝ)) by ring]
      obtain ⟨A_next, p_next, hsub, hleaf', hint'⟩ : ∃ (A_next : Finset V) (p_next : Fin q),
          A_next ⊆ C ∧ (j = r - 2 → G.IsIndepSet (A_next : Set V) ∧ t - (s + 1) ≤ A_next.card) ∧
          (j < r - 2 → p_next.val + 1 ≤ (k - 1) * (j + 2) ∧
            (1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ))) * y p_next.castSucc * (d : ℝ) ≤
              (A_next.card : ℝ) ∧
            ∀ a : (A_next : Set V),
              ((G.induce (A_next : Set V)).degree a : ℝ) < y p_next.succ * (d : ℝ)) := by
        by_cases hj2 : j = r - 2
        · have hC_pow : k ^ t ≤ Fintype.card (C : Set V) := by
            rw [card_coe_finset]; exact_mod_cast (le_max_right _ _).trans hx_out
          obtain ⟨S₀, hS₀_ind, hS₀_card⟩ := exists_isNIndepSet_of_cliqueNum_le_of_pow_le hk
            (by omega : 1 ≤ t) ((G.cliqueNum_induce_le _).trans hω) hC_pow
          exact ⟨S₀.map ⟨Subtype.val, Subtype.val_injective⟩, gc.p 0,
            fun _ ha ↦ let ⟨u, _, h⟩ := Finset.mem_map.mp ha; h ▸ u.2,
            fun _ ↦ ⟨isIndepSet_map_subtype hS₀_ind, by simp [hS₀_card]⟩, fun h ↦ by omega⟩
        · have hωC : (G.induce (C : Set V)).cliqueNum ≤ k - 1 := by
            have := cliqueNum_induce_add_one_le_of_subset_neighborSet (G := G) (v := x)
              (S := (C : Set V)) fun c hc ↦ hC_adj_x c hc
            omega
          have hpj_bd := gc.p_bound j hj_le' hj_lt_r1
          have hq_bd : (k - 1) * (j + 2) ≤ q := Nat.mul_le_mul_left (k - 1) (by omega)
          have hkj : (k - 1) * (j + 1) + (k - 1) = (k - 1) * (j + 2) := by ring
          let n : Fin ((k - 1) + 1) → ℝ := fun m ↦ y ⟨(gc.p j).val + 1 + m.val, by omega⟩ * d
          have hn0 : n 0 ≤ (Fintype.card (C : Set V) : ℝ) := by
            rw [card_coe_finset, show n 0 = y (gc.p j).succ * (d : ℝ) by
              simp only [n, Fin.val_zero, add_zero]; congr 2]
            exact (le_max_left _ _).trans hx_out
          obtain ⟨p', S₀, hS₀_card, hS₀_deg⟩ :=
            exists_induce_card_ge_and_degree_lt_real (G := G.induce (C : Set V)) (k := k - 1)
              (n := n) (by omega) hωC (fun _ ↦ mul_pos (hy_mem _).1 (by linarith)) hn0
          have hp_bd : (gc.p j).val + 1 + p'.val + 1 ≤ (k - 1) * (j + 2) := by
            have := p'.isLt; omega
          let p_next : Fin q := ⟨(gc.p j).val + 1 + p'.val, by omega⟩
          let A_next := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
          refine ⟨A_next, p_next, fun _ ha ↦ let ⟨u, _, h⟩ := Finset.mem_map.mp ha; h ▸ u.2,
            fun h ↦ by omega, fun _ ↦ ⟨hp_bd, ?_, fun a ↦ by
              obtain ⟨u, _, h⟩ := degree_induce_map_subtype (G := G) S₀ a; exact h ▸ hS₀_deg u⟩⟩
          have : 1 - ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ)) ≤ 1 := by
            linarith [show (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (2 * (t : ℝ)) by positivity]
          have : 0 ≤ y p_next.castSucc * (d : ℝ) := mul_nonneg (hy_mem _).1.le (Nat.cast_nonneg _)
          have : y p_next.castSucc * (d : ℝ) ≤ (A_next.card : ℝ) := by
            simpa [A_next, n, p_next] using hS₀_card
          nlinarith
      exact ⟨x, hx, A_next, p_next, fun h ↦ by omega, fun _ ↦ ⟨hAj'_card, hAj'_shrink,
        fun c hc ↦ ⟨hC_adj_x c (hsub hc), hC_not_U c (hsub hc)⟩,
        fun i hij ↦ (hC_disj_Ai i hij).mono_right hsub,
        fun i hij ↦ (hC_sparse i hij).subset_left hsub, hleaf', hint'⟩⟩
  have hxU : x ∉ U := Finset.disjoint_left.mp (gc.disj_U j hj_le' hj_lt_r) hx
  have hspec_x := gc.adj_spec j hj_le' hj_lt_r x hx
  have heq_w : gc.emb ⟨activePathVert hT ρ u_prev j,
      hσ.activePathVert_mem_dfsPrefix hs1 (by omega) j⟩ =
      gc.emb ⟨hT.treeParent ρ u_curr, hpMem⟩ := by congr 1; exact Subtype.ext hp_eq
  obtain ⟨emb', hemb'_curr, hemb'_old, hU'⟩ := exists_extendEmb hT hσ hs1 hst gc.emb x hxU hpMem
    (heq_w ▸ hspec_x.1) (fun u hu ha ↦ (hspec_x.2 u hu ha).trans heq_w)
  let A' : ℕ → Finset V := fun i ↦
    if i ≤ j then (gc.A i).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z
    else if i = j + 1 then A_next else ∅
  let p' : ℕ → Fin q := fun i ↦ if i ≤ j then gc.p i else p_next
  have hshrink_le : ∀ i ≤ j, (i < j ∨ j < r - 1) →
      (1 - 1 / (2 * (t : ℝ) - (s : ℝ))) * ((gc.A i).card : ℝ) ≤ ((A' i).card : ℝ) := by
    intro i hij hc; simp only [A', hij, ↓reduceIte]
    exact hij.eq_or_lt.elim (fun h ↦ h ▸ (hbelow (hc.resolve_left (h ▸ lt_irrefl _))).2.1)
      (hshrink_lt x hx i)
  have hA'_top : A' (j + 1) = A_next := by simp [A']
  have hp'_top : p' (j + 1) = p_next := by simp [p']
  refine ⟨⟨emb', A', p', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi hir; rw [hU', Finset.disjoint_insert_right]; by_cases hij : i ≤ j
    · simp only [A', hij, ↓reduceIte]
      exact ⟨by simp, (gc.disj_U i (by omega) hir).mono_left (Finset.filter_subset _ _)⟩
    · obtain rfl : i = j + 1 := by omega
      rw [hA'_top]
      exact ⟨fun hxA ↦ G.loopless.irrefl x ((hbelow (by omega)).2.2.1 x hxA).1,
        Finset.disjoint_left.mpr fun c hc ↦ ((hbelow (by omega)).2.2.1 c hc).2.1⟩
  · intro h i hhi hi hir; by_cases hij : i ≤ j
    · simp only [A', show h ≤ j by omega, hij, ↓reduceIte]
      exact (gc.disj_A h i hhi (by omega) hir).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · obtain rfl : i = j + 1 := by omega
      simp only [A', show h ≤ j by omega, ↓reduceIte, hA'_top]
      exact ((hbelow (by omega)).2.2.2.1 h (by omega)).mono_left (Finset.filter_subset _ _)
  · intro i hi hir a ha; by_cases hij : i ≤ j
    · simp only [A', hij, ↓reduceIte] at ha; obtain ⟨haA, _, hna⟩ := Finset.mem_filter.mp ha
      have hspec := gc.adj_spec i (by omega) hir a haA
      have hpi : activePathVert hT ρ (σ ⟨s + 1 - 1, by omega⟩) i = activePathVert hT ρ u_prev i :=
        hidx_s ▸ hpath_eq i hij
      have hmem1 : activePathVert hT ρ u_prev i ∈ dfsPrefix σ (s + 1) :=
        hpi ▸ hσ.activePathVert_mem_dfsPrefix (by omega) hst i
      have hw_eq : emb' ⟨activePathVert hT ρ (σ ⟨s + 1 - 1, by omega⟩) i,
          hσ.activePathVert_mem_dfsPrefix (by omega) hst i⟩ =
          gc.emb ⟨activePathVert hT ρ u_prev i, hσ.activePathVert_mem_dfsPrefix hs1 (by omega) i⟩ :=
        (congrArg emb' (Subtype.ext hpi : (⟨_, _⟩ : dfsPrefix σ (s + 1)) = ⟨_, hmem1⟩)).trans
          (hemb'_old _ _ hmem1)
      rw [hw_eq, hU']
      exact ⟨hspec.1, fun u hu ha ↦ (Finset.mem_insert.mp hu).elim
        (fun h ↦ absurd (h ▸ ha).symm hna) (fun huU ↦ hspec.2 u huU ha)⟩
    · obtain rfl : i = j + 1 := by omega
      rw [hA'_top] at ha
      have hpe : activePathVert hT ρ (σ ⟨s + 1 - 1, by omega⟩) (j + 1) = u_curr :=
        hidx_s ▸ hpath_last
      have hmem_c : u_curr ∈ dfsPrefix σ (s + 1) :=
        hpe ▸ hσ.activePathVert_mem_dfsPrefix (by omega) hst (j + 1)
      have hw_eq : emb' ⟨activePathVert hT ρ (σ ⟨s + 1 - 1, by omega⟩) (j + 1),
          hσ.activePathVert_mem_dfsPrefix (by omega) hst (j + 1)⟩ = x :=
        (congrArg emb' (Subtype.ext hpe : (⟨_, _⟩ : dfsPrefix σ (s + 1)) = ⟨_, hmem_c⟩)).trans
          (hemb'_curr hmem_c)
      rw [hw_eq, hU']; have hca := (hbelow (by omega)).2.2.1 a ha
      exact ⟨hca.1.symm, fun u hu ha ↦ (Finset.mem_insert.mp hu).elim id
        (fun huU ↦ absurd ha (hca.2.2 u huU))⟩
  · intro i hi hir; by_cases hij : i ≤ j
    · simp only [p', hij, ↓reduceIte]; exact gc.p_bound i (by omega) hir
    · obtain rfl : i = j + 1 := by omega
      rw [hp'_top]; exact ((hbelow (by omega)).2.2.2.2.2.2 (by omega)).1
  · intro i hi hir; by_cases hij : i ≤ j
    · simp only [A', p', hij, ↓reduceIte]
      exact hij.eq_or_lt.elim (fun h ↦ h ▸ (hbelow (h ▸ hir)).1) (hshrink_card_lt x hx i)
    · obtain rfl : i = j + 1 := by omega
      rw [hA'_top, hp'_top]; exact ((hbelow (by omega)).2.2.2.2.2.2 (by omega)).2.1
  · intro i hi hir a; by_cases hij : i ≤ j
    · have hsub : A' i ⊆ gc.A i := by simp [A', hij, Finset.filter_subset]
      simp only [p', hij, ↓reduceIte]
      exact lt_of_le_of_lt (by exact_mod_cast degree_induce_le_of_subset hsub a)
        (gc.deg_lt i (by omega) hir _)
    · obtain rfl : i = j + 1 := by omega
      rw [hp'_top]
      exact lt_of_le_of_lt (by exact_mod_cast degree_induce_le_of_subset hA'_top.le a)
        (((hbelow (by omega)).2.2.2.2.2.2 (by omega)).2.2 _)
  · intro hle; by_cases hj_top : j = r - 1
    · rw [show A' (r - 1) = (gc.A j).filter fun z ↦ z ≠ x ∧ ¬G.Adj x z by simp [A', hj_top]]
      exact hleaf_top hj_top
    · rw [show r - 1 = j + 1 by omega, hA'_top]
      exact (hbelow (by omega)).2.2.2.2.2.1 (by omega)
  · intro h i hhi hi hir; have hhj : h ≤ j := by omega
    have hA'h_sub : A' h ⊆ gc.A h := by simp [A', hhj, Finset.filter_subset]
    by_cases hij : i ≤ j
    · have hA'i_sub : A' i ⊆ gc.A i := by simp [A', hij, Finset.filter_subset]
      have hsp := (gc.sparse_pair h i hhi (by omega) hir).subset_right_div
        hA'i_sub hA'h_sub hy_rate_pos.le hy_rate_lt1 (hshrink_le h hhj (Or.inl (by omega)))
      rwa [one_div_step_div hst ht] at hsp
    · obtain rfl : i = j + 1 := by omega
      rw [hA'_top]
      have hsp := ((hbelow (by omega)).2.2.2.2.1 h hhj).subset_right_div
        Finset.Subset.rfl hA'h_sub hy_rate_pos.le hy_rate_lt1
        (hshrink_le h hhj (Or.inr (by omega)))
      rwa [one_div_step_div hst ht] at hsp

/-- **Sparse pair extraction.** Let `T` be a tree on `t ≥ 2` vertices of
radius at most `r ≥ 2`, `k ≥ 2`, `q = (k - 1)(r - 1)`, and `y : Fin (q + 1) → (0, 1)` satisfy
`y_{i+1} ≤ y_i / (3t)`. If `G` is `T`-free with `ω(G) ≤ k` and maximum degree `d ≥ 6t / y_{q-1}`,
then there exist `p : Fin q` and disjoint `A, B ⊆ V(G)` such that `|A| ≥ y_p d / 2`,
`|B| ≤ 2rtd`, `Δ(G[A]) < y_{p+1} d`, and every vertex of `A` has fewer than
`max (y_{p+1} d) (k^t)` neighbors outside `A ∪ B`. -/
theorem exists_sparse_pair_of_isInducedSubgraphFree
    {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hcardT : Fintype.card W = t) (hT : T.IsTree) (hrad : T.radius ≤ (r : ℕ∞))
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hfree : G.IsInducedSubgraphFree T) (hω : G.cliqueNum ≤ k)
    {d : ℕ} (hdeg_le : ∀ v : V, G.degree v ≤ d) (hdeg_ex : ∃ v : V, G.degree v = d)
    (hd : 6 * (t : ℝ) / y ⟨(k - 1) * (r - 1) - 1, by
      have : 1 ≤ (k - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega); omega⟩ ≤ (d : ℝ)) :
    ∃ (p : Fin ((k - 1) * (r - 1))) (A B : Finset V),
      Disjoint A B ∧
      y p.castSucc * (d : ℝ) / 2 ≤ (A.card : ℝ) ∧
      (B.card : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) * (d : ℝ) ∧
      (∀ v : (A : Set V), ((G.induce (A : Set V)).degree v : ℝ) < y p.succ * (d : ℝ)) ∧
      ∀ a ∈ A, ((G.neighborFinset a \ (A ∪ B)).card : ℝ) <
        max (y p.succ * (d : ℝ)) ((k : ℝ) ^ t) := by
  classical
  by_contra hno
  have hq_pos : 1 ≤ (k - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have hd_pos : 0 < d := by
    exact_mod_cast lt_of_lt_of_le (div_pos (by positivity) (hy_mem _).1) hd
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ρ, hecc⟩ := exists_eccent_le_of_radius_le (T := T) hrad
  obtain ⟨σ₀, hσ₀_root, hσ₀_dfs⟩ := exists_isDfsEnumeration hT ρ
  let σ : Fin t ≃ W := (finCongr hcardT.symm).trans σ₀
  have hσ_root : σ ⟨0, by omega⟩ = ρ := by simpa [σ, finCongr] using hσ₀_root
  have hσ_dfs : IsDfsEnumeration hT σ := (isDfsEnumeration_iff hT σ).mpr fun i hi ↦ by
    simpa [σ, finCongr] using
      (isDfsEnumeration_iff hT σ₀).mp hσ₀_dfs (Fin.cast hcardT.symm i) (by simp; omega)
  have hbuild : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t),
      Nonempty (GoodCopy hT hσ_dfs G k r y d s hs1 hst) := fun s ↦ by
    induction s with
    | zero => intro hs1; omega
    | succ m ih =>
      intro hs1 hst; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact goodCopy_base hT hσ_dfs hk hr ht hy_mem hω hd_pos hdeg_ex
      · obtain ⟨gc⟩ := ih hm_pos (by omega)
        exact goodCopy_step hT hσ_dfs hk hr ht (hσ_root.symm ▸ hecc) hy_mem hy_dec hω
          hdeg_le hd hno hm_pos (by omega) gc
  obtain ⟨gc⟩ := hbuild t (by omega) le_rfl
  exact hfree ⟨gc.emb.comp ⟨⟨fun w ↦ ⟨w, mem_dfsPrefix_iff.mpr (σ.symm w).isLt⟩,
    fun _ _ h ↦ congrArg Subtype.val h⟩, fun {_ _} ↦ Iff.rfl⟩⟩

end KeyLemmaOne

/-! ### 4. Global Sparsification -/

section KeySparsification

private lemma exists_partition_sparse_buckets {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {k r t : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t) (hcardT : Fintype.card W = t) (hT : T.IsTree)
    (hrad : T.radius ≤ (r : ℕ∞)) {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hfree : G.IsInducedSubgraphFree T) (hω : G.cliqueNum ≤ k) {d : ℝ} (hd : 0 < d)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ d) :
    ∀ (m : ℕ) (F : Finset V), F.card = m →
      ∃ (C D : Fin ((k - 1) * (r - 1)) → Finset V), (∀ p, C p ⊆ F ∧ D p ⊆ F) ∧
        (F.card : ℝ) ≤ ∑ p : Fin ((k - 1) * (r - 1)), (((C p).card : ℝ) + ((D p).card : ℝ)) ∧
        (∀ p, (4 * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * ((D p).card : ℝ) ≤ ((C p).card : ℝ)) ∧
        ∀ p, (∑ v ∈ C p, (((C p).filter (G.Adj v)).card : ℝ)) ≤
          3 * max (y p.succ * d) ((k : ℝ) ^ t) * ((C p).card : ℝ) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hFcard
    let q := (k - 1) * (r - 1); have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, by simp,
        fun _ ↦ by simp, fun _ ↦ by simp⟩
    · let GF : SimpleGraph (F : Set V) := G.induce (F : Set V)
      obtain ⟨v_max, -, hv_max⟩ := Finset.exists_max_image Finset.univ
        (fun u : (F : Set V) ↦ GF.degree u) (let ⟨v, hv⟩ := hFne; ⟨⟨v, hv⟩, Finset.mem_univ _⟩)
      let d' := GF.degree v_max
      have hd'_le : ∀ u : (F : Set V), GF.degree u ≤ d' := fun u ↦ hv_max u (Finset.mem_univ u)
      have hd'_le_d : (d' : ℝ) ≤ d :=
        (show (d' : ℝ) ≤ (G.degree v_max.1 : ℝ) by
          exact_mod_cast degree_induce_le_degree F v_max).trans (hdeg v_max.1)
      have hmap_sub : ∀ S : Finset (F : Set V), S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ F :=
        fun _ _ hv ↦ let ⟨u, _, h⟩ := Finset.mem_map.mp hv; h ▸ u.2
      obtain ⟨p₀, A, B, hA_sub, hB_sub, hdisj_AB, hA_ne, hAB_ratio, hA_deg, hA_out⟩ :
          ∃ (p₀ : Fin q) (A B : Finset V), A ⊆ F ∧ B ⊆ F ∧ Disjoint A B ∧ A.Nonempty ∧
            (4 * (r : ℝ) * (t : ℝ))⁻¹ * y p₀.castSucc * (B.card : ℝ) ≤ (A.card : ℝ) ∧
            (∀ v : (A : Set V), ((G.induce (A : Set V)).degree v : ℝ) < y p₀.succ * d) ∧
            ∀ a ∈ A, (((F \ (A ∪ B)).filter (G.Adj a)).card : ℝ) ≤
              max (y p₀.succ * d) ((k : ℝ) ^ t) := by
        by_cases hbig : 6 * (t : ℝ) / y ⟨q - 1, by omega⟩ ≤ (d' : ℝ)
        · obtain ⟨p₀, A₀, B₀, hdisj₀, hA₀, hB₀, hdeg₀, hout₀⟩ :=
            exists_sparse_pair_of_isInducedSubgraphFree (G := GF) hk hr ht hcardT hT hrad
              hy_mem hy_dec (hfree.induce _) ((G.cliqueNum_induce_le _).trans hω)
              hd'_le ⟨v_max, rfl⟩ hbig
          let A := A₀.map ⟨Subtype.val, Subtype.val_injective⟩
          let B := B₀.map ⟨Subtype.val, Subtype.val_injective⟩
          have hd'_pos : (0 : ℝ) < (d' : ℝ) :=
            lt_of_lt_of_le (div_pos (by positivity) (hy_mem _).1) hbig
          refine ⟨p₀, A, B, hmap_sub A₀, hmap_sub B₀,
            Finset.disjoint_left.mpr fun _ hvA hvB ↦ by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvA
              obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp hvB
              exact Finset.disjoint_left.mp hdisj₀ hu ((Subtype.ext hwv.symm : u = w) ▸ hw),
            Finset.card_pos.mp (by
              have : (0 : ℝ) < (A.card : ℝ) := by
                have := div_pos (mul_pos (hy_mem p₀.castSucc).1 hd'_pos) two_pos
                simp only [A, Finset.card_map]; linarith
              exact_mod_cast this), ?_, ?_, ?_⟩
          · simp only [A, B, Finset.card_map]
            have hmul := mul_le_mul_of_nonneg_left hB₀
              (mul_nonneg (by positivity : (0 : ℝ) ≤ (4 * (r : ℝ) * (t : ℝ))⁻¹)
                (hy_mem p₀.castSucc).1.le)
            have : (0 : ℝ) < 4 * (r : ℝ) * (t : ℝ) := by positivity
            have heq : (4 * (r : ℝ) * (t : ℝ))⁻¹ * y p₀.castSucc *
                (2 * (r : ℝ) * (t : ℝ) * (d' : ℝ)) = y p₀.castSucc * (d' : ℝ) / 2 := by
              field_simp; ring
            linarith
          · intro v; obtain ⟨u, _, hdeg_eq⟩ := degree_induce_map_subtype (G := G) A₀ v
            have := mul_le_mul_of_nonneg_left hd'_le_d (hy_mem p₀.succ).1.le
            rw [hdeg_eq]; linarith [hdeg₀ u]
          · intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
            have hle_card : ((F \ (A ∪ B)).filter (G.Adj a₀.1)).card ≤
                (GF.neighborFinset a₀ \ (A₀ ∪ B₀)).card := by
              rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
              refine Finset.card_le_card fun w hw ↦ ?_
              obtain ⟨⟨hwF, hwA, hwB⟩, hadj⟩ := by
                simpa [Finset.mem_filter, Finset.mem_sdiff] using hw
              exact Finset.mem_map.mpr ⟨⟨w, hwF⟩, Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset GF a₀ ⟨w, hwF⟩).mpr hadj, fun hm ↦
                  (Finset.mem_union.mp hm).elim
                    (fun h ↦ hwA (Finset.mem_map.mpr ⟨⟨w, hwF⟩, h, rfl⟩))
                    (fun h ↦ hwB (Finset.mem_map.mpr ⟨⟨w, hwF⟩, h, rfl⟩))⟩, rfl⟩
            exact (show (((F \ (A ∪ B)).filter (G.Adj a₀.1)).card : ℝ) ≤
              ((GF.neighborFinset a₀ \ (A₀ ∪ B₀)).card : ℝ) by exact_mod_cast hle_card).trans
              ((hout₀ a₀ ha₀).le.trans
                (max_le_max_right _ (mul_le_mul_of_nonneg_left hd'_le_d (hy_mem _).1.le)))
        · push Not at hbig
          have hind := indepNum_ge_div_maxDegree_add_one (G := GF) (d := (d' : ℝ))
            (Nat.cast_nonneg d') (fun u ↦ by exact_mod_cast hd'_le u)
          obtain ⟨A₀, hA₀_ind, hA₀_card⟩ := GF.exists_isNIndepSet_indepNum
          let A := A₀.map ⟨Subtype.val, Subtype.val_injective⟩
          let B := F \ A; let p₀ : Fin q := ⟨q - 1, by omega⟩
          have hA_card : (A.card : ℝ) = (GF.indepNum : ℝ) := by simp [A, hA₀_card]
          have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFne.card_pos
          rw [card_coe_finset, ← hA_card] at hind
          refine ⟨p₀, A, B, hmap_sub A₀, Finset.sdiff_subset, Finset.disjoint_sdiff,
            Finset.card_pos.mp (by
              have : (0 : ℝ) < (A.card : ℝ) :=
                lt_of_lt_of_le (by positivity : (0 : ℝ) < (F.card : ℝ) / ((d' : ℝ) + 1)) hind
              exact_mod_cast this), ?_,
            fun v ↦ by
              rw [degree_induce_eq_zero_of_isIndepSet (isIndepSet_map_subtype hA₀_ind) v,
                Nat.cast_zero]
              exact mul_pos (hy_mem _).1 hd,
            fun _ _ ↦ by
              have hem : F \ (A ∪ B) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr fun v hv ↦
                if h : v ∈ A then Finset.mem_union_left _ h
                else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
              rw [hem, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
              exact le_max_of_le_left (mul_pos (hy_mem _).1 hd).le⟩
          have hF_eq : (B.card : ℝ) + (A.card : ℝ) = (F.card : ℝ) := by
            exact_mod_cast Finset.card_sdiff_add_card_eq_card (hmap_sub A₀)
          rw [div_le_iff₀ (by positivity)] at hind
          have hB_le : (B.card : ℝ) ≤ (d' : ℝ) * (A.card : ℝ) := by linarith
          have hdy : (d' : ℝ) * y p₀.castSucc ≤ 6 * (t : ℝ) :=
            ((lt_div_iff₀ (hy_mem _).1).mp hbig).le
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have h6_le : 6 * (t : ℝ) ≤ 4 * (r : ℝ) * (t : ℝ) := by nlinarith
          rw [show (4 * (r : ℝ) * (t : ℝ))⁻¹ * y p₀.castSucc * (B.card : ℝ) =
              (y p₀.castSucc * (B.card : ℝ)) / (4 * (r : ℝ) * (t : ℝ)) by ring,
            div_le_iff₀ (by positivity)]
          have : y p₀.castSucc * (B.card : ℝ) ≤ ((d' : ℝ) * y p₀.castSucc) * (A.card : ℝ) := by
            nlinarith [(hy_mem p₀.castSucc).1]
          have := mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg (α := ℝ) A.card); nlinarith
      let F' := F \ (A ∪ B)
      have hF'_lt : F'.card < m := by
        rw [← hFcard]
        refine Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro h; obtain ⟨a, ha⟩ := hA_ne
        exact (Finset.mem_sdiff.mp (h.symm ▸ hA_sub ha : a ∈ F')).2 (Finset.mem_union_left _ ha)
      obtain ⟨C', D', hCD'_sub, hF'_sum, hCD'_ratio, hCD'_edge⟩ := ih F'.card hF'_lt F' rfl
      let C : Fin q → Finset V := fun p ↦ if p = p₀ then A ∪ C' p₀ else C' p
      let D : Fin q → Finset V := fun p ↦ if p = p₀ then B ∪ D' p₀ else D' p
      have hdisj_AC' : Disjoint A (C' p₀) := Finset.disjoint_left.mpr fun a ha haC' ↦
        (Finset.mem_sdiff.mp ((hCD'_sub p₀).1 haC')).2 (Finset.mem_union_left _ ha)
      have hdisj_BD' : Disjoint B (D' p₀) := Finset.disjoint_left.mpr fun b hb hbD' ↦
        (Finset.mem_sdiff.mp ((hCD'_sub p₀).2 hbD')).2 (Finset.mem_union_right _ hb)
      refine ⟨C, D, fun p ↦ ?_, ?_, fun p ↦ ?_, fun p ↦ ?_⟩
      · by_cases hp : p = p₀
        · subst hp; simp only [C, D, ↓reduceIte]
          exact ⟨Finset.union_subset hA_sub ((hCD'_sub p).1.trans Finset.sdiff_subset),
            Finset.union_subset hB_sub ((hCD'_sub p).2.trans Finset.sdiff_subset)⟩
        · simp only [C, D, hp, ↓reduceIte]
          exact ⟨(hCD'_sub p).1.trans Finset.sdiff_subset, (hCD'_sub p).2.trans Finset.sdiff_subset⟩
      · have hF_split : (F'.card : ℝ) + ((A.card : ℝ) + (B.card : ℝ)) = (F.card : ℝ) := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA_sub hB_sub)
          rw [Finset.card_union_of_disjoint hdisj_AB] at h1; exact_mod_cast h1
        have hsum_eq : ∑ p : Fin q, (((C p).card : ℝ) + ((D p).card : ℝ)) =
            (A.card : ℝ) + (B.card : ℝ) +
              ∑ p : Fin q, (((C' p).card : ℝ) + ((D' p).card : ℝ)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
            show ∑ p ∈ Finset.univ.erase p₀, (((C p).card : ℝ) + ((D p).card : ℝ)) =
              ∑ p ∈ Finset.univ.erase p₀, (((C' p).card : ℝ) + ((D' p).card : ℝ)) from
              Finset.sum_congr rfl fun p hp ↦ by simp [C, D, (Finset.mem_erase.mp hp).1]]
          simp only [C, D, ↓reduceIte, Finset.card_union_of_disjoint hdisj_AC',
            Finset.card_union_of_disjoint hdisj_BD', Nat.cast_add]; ring
        linarith
      · by_cases hp : p = p₀
        · subst hp; simp only [C, D, ↓reduceIte, Finset.card_union_of_disjoint hdisj_AC',
            Finset.card_union_of_disjoint hdisj_BD', Nat.cast_add]; linarith [hCD'_ratio p]
        · simp only [C, D, hp, ↓reduceIte]; exact hCD'_ratio p
      · by_cases hp : p = p₀
        · subst hp; simp only [C, ↓reduceIte]
          have hsplit : ∑ v ∈ A ∪ C' p, (((A ∪ C' p).filter (G.Adj v)).card : ℝ) =
              (∑ a ∈ A, ((A.filter (G.Adj a)).card : ℝ)) +
              2 * (∑ a ∈ A, (((C' p).filter (G.Adj a)).card : ℝ)) +
              (∑ b ∈ C' p, (((C' p).filter (G.Adj b)).card : ℝ)) := by
            exact_mod_cast sum_card_filter_adj_union (G := G) hdisj_AC'
          rw [hsplit, Finset.card_union_of_disjoint hdisj_AC', Nat.cast_add]
          have hA_in : ∑ a ∈ A, ((A.filter (G.Adj a)).card : ℝ) ≤
              max (y p.succ * d) ((k : ℝ) ^ t) * (A.card : ℝ) :=
            (Finset.sum_le_sum (g := fun _ ↦ max (y p.succ * d) ((k : ℝ) ^ t)) fun a ha ↦ by
              have hda := hA_deg ⟨a, ha⟩; rw [degree_induce_eq_card_filter] at hda
              exact hda.le.trans (le_max_left _ _)).trans (by simp [mul_comm])
          have hAC'_cross : ∑ a ∈ A, (((C' p).filter (G.Adj a)).card : ℝ) ≤
              max (y p.succ * d) ((k : ℝ) ^ t) * (A.card : ℝ) :=
            (Finset.sum_le_sum (g := fun _ ↦ max (y p.succ * d) ((k : ℝ) ^ t)) fun a ha ↦
              (show (((C' p).filter (G.Adj a)).card : ℝ) ≤ ((F'.filter (G.Adj a)).card : ℝ) by
                exact_mod_cast Finset.card_le_card
                  (Finset.filter_subset_filter _ (hCD'_sub p).1)).trans
                (hA_out a ha)).trans (by simp [mul_comm])
          linarith [hCD'_edge p]
        · simp only [C, hp, ↓reduceIte]; exact hCD'_edge p

/-- **Global sparsification.** Let `T` be a tree on `t ≥ 2` vertices of radius
at most `r ≥ 2`, `k ≥ 2`, `q = (k - 1)(r - 1)`, and `y : Fin (q + 1) → (0, 1)` satisfy
`y_{i+1} ≤ y_i / (3t)`. If `G` is `T`-free with `ω(G) ≤ k` and every vertex has degree at most
`d > 0`, then there exist `p : Fin q` and `S ⊆ V(G)` with
`|S| ≥ (20 q r t k^t)⁻¹ y_p |V(G)|` and `Δ(G[S]) < y_{p+1} d`. -/
theorem exists_induce_sparse_of_isInducedSubgraphFree
    {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hcardT : Fintype.card W = t) (hT : T.IsTree) (hrad : T.radius ≤ (r : ℕ∞))
    {y : Fin ((k - 1) * (r - 1) + 1) → ℝ}
    (hy_mem : ∀ i, 0 < y i ∧ y i < 1)
    (hy_dec : ∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ)))
    (hfree : G.IsInducedSubgraphFree T) (hω : G.cliqueNum ≤ k)
    {d : ℝ} (hd : 0 < d) (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ d) :
    ∃ (p : Fin ((k - 1) * (r - 1))) (S : Finset V),
      ((20 * (((k - 1) * (r - 1) : ℕ) : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹) *
        y p.castSucc * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
      ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < y p.succ * d := by
  classical
  let q := (k - 1) * (r - 1); have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨⟨0, hq_pos⟩, ∅, by simp, fun v ↦ False.elim (by simpa using v.2)⟩
  | inr _ =>
    obtain ⟨C, D, -, hsum_all, hratio, hedge⟩ :=
      exists_partition_sparse_buckets hk hr ht hcardT hT hrad hy_mem hy_dec hfree hω hd hdeg
        (Fintype.card V) Finset.univ Finset.card_univ
    obtain ⟨p, -, hp_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin q ↦ ((C i).card : ℝ) + ((D i).card : ℝ)) ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
    have hp_ge : (Fintype.card V : ℝ) / (q : ℝ) ≤ ((C p).card : ℝ) + ((D p).card : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
      exact (by simpa using hsum_all : (Fintype.card V : ℝ) ≤ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hp_max i (Finset.mem_univ i)).trans (by simp; ring_nf; rfl)
    let Cp := C p
    have hCp_ge : (5 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * (Fintype.card V : ℝ) ≤
        (Cp.card : ℝ) := by
      have hrt : (1 : ℝ) ≤ (r : ℝ) * (t : ℝ) := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        nlinarith
      have hDp_le : y p.castSucc * ((D p).card : ℝ) ≤ 4 * (r : ℝ) * (t : ℝ) * (Cp.card : ℝ) := by
        have h := hratio p
        rw [show (4 * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * ((D p).card : ℝ) =
            (y p.castSucc * ((D p).card : ℝ)) / (4 * (r : ℝ) * (t : ℝ)) by ring,
          div_le_iff₀ (by positivity)] at h; linarith
      have hV_le : y p.castSucc * ((Fintype.card V : ℝ) / (q : ℝ)) ≤
          5 * (r : ℝ) * (t : ℝ) * (Cp.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hp_ge (hy_mem p.castSucc).1.le).trans
          (by nlinarith [(hy_mem p.castSucc).2, Nat.cast_nonneg (α := ℝ) Cp.card])
      rw [show (5 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * (Fintype.card V : ℝ) =
          (y p.castSucc * (Fintype.card V : ℝ)) / (5 * (q : ℝ) * (r : ℝ) * (t : ℝ)) by ring,
        div_le_iff₀ (by positivity)]
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hV_le hqR.le,
        show y p.castSucc * ((Fintype.card V : ℝ) / (q : ℝ)) * (q : ℝ) =
          y p.castSucc * (Fintype.card V : ℝ) by field_simp]
    let GC : SimpleGraph (Cp : Set V) := G.induce (Cp : Set V)
    have hkt_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ t := (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)) ▸
      (pow_le_pow_right₀ (by norm_num) ht).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) t)
    by_cases hcase : y p.succ * d ≤ (k : ℝ) ^ t
    · have h2e : (2 * GC.edgeFinset.card : ℝ) ≤
          (3 * (k : ℝ) ^ t) * (Fintype.card (Cp : Set V) : ℝ) := by
        have hsum := hedge p; rw [max_eq_right hcase] at hsum; rw [card_coe_finset]
        exact (show (2 * GC.edgeFinset.card : ℝ) = ∑ v ∈ Cp, ((Cp.filter (G.Adj v)).card : ℝ) by
          exact_mod_cast (sum_card_filter_eq_twice_card_edges (G := G) Cp).symm) ▸ hsum
      have hind := indepNum_ge_of_card_edgeFinset_le (G := GC) (c := 3 * (k : ℝ) ^ t)
        (by positivity) h2e
      rw [card_coe_finset] at hind; obtain ⟨S₀, hS₀_ind, hS₀_card⟩ := GC.exists_isNIndepSet_indepNum
      refine ⟨p, S₀.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, fun v ↦ by
        rw [degree_induce_eq_zero_of_isIndepSet (isIndepSet_map_subtype hS₀_ind) v, Nat.cast_zero]
        exact mul_pos (hy_mem _).1 hd⟩
      rw [Finset.card_map, hS₀_card]
      have hinv : (4 * (k : ℝ) ^ t)⁻¹ ≤ (3 * (k : ℝ) ^ t + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have heq : (20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹ * y p.castSucc *
          (Fintype.card V : ℝ) = (4 * (k : ℝ) ^ t)⁻¹ *
            ((5 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * (Fintype.card V : ℝ)) := by
        field_simp; ring
      exact heq.le.trans <| (mul_le_mul_of_nonneg_left hCp_ge (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)).trans
          (by simpa [div_eq_inv_mul] using hind)
    · push Not at hcase
      have hsum_deg : ∑ v : (Cp : Set V), (GC.degree v : ℝ) ≤
          3 * (y p.succ * d) * (Cp.card : ℝ) := by
        have hsum := hedge p; rw [max_eq_left hcase.le] at hsum
        rwa [show ∑ v : (Cp : Set V), (GC.degree v : ℝ) =
            ∑ v ∈ Cp, ((Cp.filter (G.Adj v)).card : ℝ) by
          rw [← Finset.sum_coe_sort Cp]
          exact Finset.sum_congr rfl fun v _ ↦ by exact_mod_cast degree_induce_eq_card_filter Cp v]
      let S'₀ : Finset (Cp : Set V) :=
        Finset.univ.filter fun v ↦ (GC.degree v : ℝ) < 6 * (y p.succ * d)
      let Bad : Finset (Cp : Set V) :=
        Finset.univ.filter fun v ↦ ¬((GC.degree v : ℝ) < 6 * (y p.succ * d))
      have hbad_le : (Bad.card : ℝ) ≤ (Cp.card : ℝ) / 2 := by
        have h1 : (Bad.card : ℝ) * (6 * (y p.succ * d)) ≤ ∑ v ∈ Bad, (GC.degree v : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v hv ↦ not_lt.mp (Finset.mem_filter.mp hv).2
        have h2 : ∑ v ∈ Bad, (GC.degree v : ℝ) ≤ ∑ v : (Cp : Set V), (GC.degree v : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        nlinarith [mul_pos (hy_mem p.succ).1 hd]
      have hS'₀_ge : (Cp.card : ℝ) / 2 ≤ (S'₀.card : ℝ) := by
        have hpart := card_filter_add_not (Finset.univ : Finset (Cp : Set V))
          (fun v ↦ (GC.degree v : ℝ) < 6 * (y p.succ * d))
        rw [Finset.card_univ, card_coe_finset] at hpart
        have : (S'₀.card : ℝ) + (Bad.card : ℝ) = (Cp.card : ℝ) := by exact_mod_cast hpart
        linarith
      let GS' : SimpleGraph (S'₀ : Set (Cp : Set V)) := GC.induce (S'₀ : Set (Cp : Set V))
      obtain ⟨S₁, hS₁_card, hS₁_deg⟩ :=
        exists_induce_card_div_and_degree_lt (G := GS') (d := 6 * (y p.succ * d))
          (mul_pos (by norm_num) (mul_pos (hy_mem _).1 hd)) (n := 6) (by omega) fun v ↦
            lt_of_le_of_lt (by exact_mod_cast degree_induce_le_degree S'₀ v)
              (Finset.mem_filter.mp v.2).2
      rw [card_coe_finset] at hS₁_card
      let embV : (S'₀ : Set (Cp : Set V)) ↪ V :=
        ⟨fun x ↦ x.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
      let S := S₁.map embV; refine ⟨p, S, ?_, fun v ↦ ?_⟩
      · rw [show (S.card : ℝ) = (S₁.card : ℝ) by simp [S]]
        have hqrt_nn : (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (t : ℝ) := by positivity
        have hinv : (20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹ ≤
            (60 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        have h1 : (20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹ * y p.castSucc *
              (Fintype.card V : ℝ) ≤ (60 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ *
                (y p.castSucc * (Fintype.card V : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hinv (mul_nonneg (hy_mem _).1.le (Nat.cast_nonneg _))
        have h2 : (60 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ * (y p.castSucc * (Fintype.card V : ℝ)) =
            ((5 * (q : ℝ) * (r : ℝ) * (t : ℝ))⁻¹ * y p.castSucc * (Fintype.card V : ℝ)) / 12 := by
          field_simp; ring
        have h3 : (S'₀.card : ℝ) / 6 ≤ (S₁.card : ℝ) := by simpa using hS₁_card
        linarith
      · obtain ⟨u, huS₁, huv⟩ := Finset.mem_map.mp v.2
        have hdeg_eq : (G.induce (S : Set V)).degree v =
            (GS'.induce (S₁ : Set (S'₀ : Set (Cp : Set V)))).degree ⟨u, huS₁⟩ := by
          rw [degree_induce_eq_card_filter, degree_induce_eq_card_filter, Finset.filter_map,
            Finset.card_map]
          congr 1; ext w
          simp only [Finset.mem_filter, Function.comp_apply, embV, GS', GC, induce_adj]
          exact and_congr_right fun _ ↦ by rw [← huv]; rfl
        rw [hdeg_eq]; have : 6 * (y p.succ * d) / ((6 : ℕ) : ℝ) = y p.succ * d := by norm_num
        linarith [hS₁_deg ⟨u, huS₁⟩]

/-- **Case-1 counterexample to literal `\label{lem:key}` (`paper.tex:429–436`) without `0 < d`.**
At `d = 0` on `G = ⊥ : SimpleGraph (ULift (Fin 1))` (with `k = r = t = 2`, `T ≃g pathGraph 2`,
and `y = ![1 / 2, 1 / 12]`), all literal hypotheses of `\label{lem:key}` (including `0 ≤ d`) hold,
yet no subset `S` satisfies `|S| ≥ (20 q r t k^t)⁻¹ y_p |V|` and `Δ(G[S]) < y_{p+1} d = 0`. -/
theorem exists_counterexample_lem_key_d_zero.{u, v} :
    ∃ (k r t : ℕ), 2 ≤ k ∧ 2 ≤ r ∧ 2 ≤ t ∧
      ∃ (W : Type u) (V : Type v) (_ : Fintype W) (_ : Fintype V)
        (T : SimpleGraph W) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (y : Fin ((k - 1) * (r - 1) + 1) → ℝ) (d : ℝ),
        Fintype.card W = t ∧ T.IsTree ∧ T.radius ≤ (r : ℕ∞) ∧
        (∀ i, 0 < y i ∧ y i < 1) ∧
        (∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ))) ∧
        G.IsInducedSubgraphFree T ∧ G.cliqueNum ≤ k ∧
        (∀ v : V, (G.degree v : ℝ) ≤ d) ∧ 0 ≤ d ∧
        ¬ ∃ (p : Fin ((k - 1) * (r - 1))) (S : Finset V),
          ((20 * (((k - 1) * (r - 1) : ℕ) : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹) *
            y p.castSucc * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
          ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < y p.succ * d := by
  classical
  let T₀ := pathGraph 2
  let T : SimpleGraph (ULift.{u} (Fin 2)) := T₀.comap ULift.down
  let G : SimpleGraph (ULift.{v} (Fin 1)) := ⊥
  let isoT : T₀ ≃g T := ⟨Equiv.ulift.symm, Iff.rfl⟩
  let y : Fin ((2 - 1) * (2 - 1) + 1) → ℝ := ![1 / 2, 1 / 12]
  have hT₀ : T₀.IsTree := isTree_pathGraph.mpr (by decide)
  have hT : T.IsTree := ⟨(isoT.connected_iff).mp hT₀.1, (isoT.isAcyclic_iff).mp hT₀.2⟩
  have hrad : T.radius ≤ (2 : ℕ∞) := by
    refine (iInf_le (fun w : ULift.{u} (Fin 2) ↦ T.eccent w) (ULift.up 0)).trans ?_
    refine iSup_le fun w ↦ ?_
    rcases w with ⟨a⟩
    change T.edist (isoT 0) (isoT a) ≤ 2
    rw [isoT.edist_eq 0 a]
    fin_cases a
    · simp
    · exact (edist_le (Adj.toWalk (by decide : T₀.Adj 0 1))).trans (by decide)
  have hfree : G.IsInducedSubgraphFree T := by
    rintro ⟨f⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (Equiv.ulift.symm.injective (f.injective (Subsingleton.elim _ _)))
  have hω : G.cliqueNum ≤ 2 := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    rw [← hK.2]
    exact (Finset.card_le_univ K).trans (by simp)
  refine ⟨2, 2, 2, le_rfl, le_rfl, le_rfl,
    ULift.{u} (Fin 2), ULift.{v} (Fin 1), inferInstance, inferInstance, T, G, inferInstance, y, 0,
    by simp, hT, hrad, ?_, ?_, hfree, hω, fun _ ↦ by simp [G], le_rfl, ?_⟩
  · intro i
    fin_cases i <;> norm_num [y]
  · intro i
    fin_cases i; norm_num [y]
  · rintro ⟨p, S, hcard, hdeg⟩
    have hp0 : p = 0 := Fin.eq_zero p
    subst hp0
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have hV1 : (Fintype.card (ULift.{v} (Fin 1)) : ℝ) = 1 := by simp
      have h0 : y (0 : Fin 1).castSucc = 1 / 2 := by norm_num [y]
      rw [hV1, h0] at hcard
      norm_num at hcard
      linarith
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
    have hlt := hdeg ⟨v, hv⟩
    simp only [mul_zero] at hlt
    exact not_lt_of_ge (Nat.cast_nonneg _) hlt

/-- **Non-vacuity witness for repaired `\label{lem:key}`**
(`exists_induce_sparse_of_isInducedSubgraphFree`) with `0 < d`. All hypotheses hold jointly on
`G ≃g cycleGraph 5` (`d = 2 > 0`, `k = 2`, `r = 2`, `t = 5`, `T ≃g pathGraph 5`,
`y = ![1 / 2, 1 / 30]`), yielding a sparse subset `S`. -/
theorem exists_nonvacuity_lem_key.{u, v} :
    ∃ (k r t : ℕ), 2 ≤ k ∧ 2 ≤ r ∧ 2 ≤ t ∧
      ∃ (W : Type u) (V : Type v) (_ : Fintype W) (_ : Fintype V)
        (T : SimpleGraph W) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (y : Fin ((k - 1) * (r - 1) + 1) → ℝ) (d : ℝ),
        Fintype.card W = t ∧ T.IsTree ∧ T.radius ≤ (r : ℕ∞) ∧
        (∀ i, 0 < y i ∧ y i < 1) ∧
        (∀ i : Fin ((k - 1) * (r - 1)), y i.succ ≤ y i.castSucc / (3 * (t : ℝ))) ∧
        G.IsInducedSubgraphFree T ∧ G.cliqueNum ≤ k ∧
        0 < d ∧ (∀ v : V, (G.degree v : ℝ) ≤ d) ∧
        ∃ (p : Fin ((k - 1) * (r - 1))) (S : Finset V),
          ((20 * (((k - 1) * (r - 1) : ℕ) : ℝ) * (r : ℝ) * (t : ℝ) * (k : ℝ) ^ t)⁻¹) *
            y p.castSucc * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
          ∀ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) < y p.succ * d := by
  classical
  let T₀ := pathGraph 5
  let G₀ := cycleGraph 5
  let T : SimpleGraph (ULift.{u} (Fin 5)) := T₀.comap ULift.down
  let G : SimpleGraph (ULift.{v} (Fin 5)) := G₀.comap ULift.down
  let isoT : T₀ ≃g T := ⟨Equiv.ulift.symm, Iff.rfl⟩
  let isoG : G₀ ≃g G := ⟨Equiv.ulift.symm, Iff.rfl⟩
  let y : Fin ((2 - 1) * (2 - 1) + 1) → ℝ := ![1 / 2, 1 / 30]
  have hT₀ : T₀.IsTree := isTree_pathGraph.mpr (by decide)
  have hT : T.IsTree := ⟨(isoT.connected_iff).mp hT₀.1, (isoT.isAcyclic_iff).mp hT₀.2⟩
  have hrad : T.radius ≤ (2 : ℕ∞) := by
    refine (iInf_le (fun w : ULift.{u} (Fin 5) ↦ T.eccent w) (ULift.up 2)).trans ?_
    refine iSup_le fun w ↦ ?_
    rcases w with ⟨a⟩
    change T.edist (isoT 2) (isoT a) ≤ 2
    rw [isoT.edist_eq 2 a]
    fin_cases a
    · exact (edist_le ((Adj.toWalk (by decide : T₀.Adj 2 1)).append
        (Adj.toWalk (by decide : T₀.Adj 1 0)))).trans (by decide)
    · exact (edist_le (Adj.toWalk (by decide : T₀.Adj 2 1))).trans (by decide)
    · simp
    · exact (edist_le (Adj.toWalk (by decide : T₀.Adj 2 3))).trans (by decide)
    · exact (edist_le ((Adj.toWalk (by decide : T₀.Adj 2 3)).append
        (Adj.toWalk (by decide : T₀.Adj 3 4)))).trans (by decide)
  have hfree : G.IsInducedSubgraphFree T := by
    rintro ⟨f⟩
    let g : T₀ ↪g G₀ := (isoG.symm.toEmbedding.comp f).comp isoT.toEmbedding
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
    have hdeg_eq : G₀.degree (g 0) = T₀.degree 0 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ (hbij.surjective y).choose) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset] at hy ⊢
        exact g.map_rel_iff.mp ((hbij.surjective y).choose_spec.symm ▸ hy)
      · intro y₁ _ y₂ _ h
        calc y₁ = g ((hbij.surjective y₁).choose) := (hbij.surjective y₁).choose_spec.symm
        _ = g ((hbij.surjective y₂).choose) := by rw [h]
        _ = y₂ := (hbij.surjective y₂).choose_spec
      · intro x hx
        rw [mem_neighborFinset] at hx
        refine ⟨g x, (mem_neighborFinset _ _ _).mpr (g.map_rel_iff.mpr hx), ?_⟩
        exact g.injective (hbij.surjective (g x)).choose_spec
    have hG0 : G₀.degree (g 0) = 2 := by
      have h_all : ∀ v : Fin 5, G₀.degree v = 2 := fun v ↦ by fin_cases v <;> decide
      exact h_all (g 0)
    have hT0 : T₀.degree 0 = 1 := by decide
    omega
  have hω : G.cliqueNum ≤ 2 := by
    by_contra hlt; push Not at hlt
    obtain ⟨S, hS_cl, hS_card⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨K, hKS, hK_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    let K₀ : Finset (Fin 5) := K.map ⟨ULift.down, ULift.down_injective⟩
    have hK₀ : G₀.IsNClique 3 K₀ := by
      refine ⟨fun a ha b hb hab ↦ ?_, by simpa [K₀] using hK_card⟩
      simp only [K₀, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
      exact hS_cl (hKS hu) (hKS hv) fun huv ↦ hab (congrArg ULift.down huv)
    have hno : ¬ ∃ A : Finset (Fin 5), G₀.IsNClique 3 A := by decide
    exact hno ⟨K₀, hK₀⟩
  have hdeg : ∀ v : ULift.{v} (Fin 5), (G.degree v : ℝ) ≤ 2 := fun v ↦ by
    have hG0 : ∀ x : Fin 5, G₀.degree x = 2 := fun x ↦ by fin_cases x <;> decide
    have hdv : G.degree v = G₀.degree v.down := isoG.degree_eq v.down
    rw [hdv, hG0]
    norm_num
  have hy_mem : ∀ i, 0 < y i ∧ y i < 1 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hy_dec : ∀ i : Fin ((2 - 1) * (2 - 1)), y i.succ ≤ y i.castSucc / (3 * (5 : ℝ)) :=
    fun i ↦ by fin_cases i; norm_num [y]
  exact ⟨2, 2, 5, le_rfl, le_rfl, by decide,
    ULift.{u} (Fin 5), ULift.{v} (Fin 5), inferInstance, inferInstance, T, G, inferInstance, y, 2,
    by simp, hT, hrad, hy_mem, hy_dec, hfree, hω, by norm_num, hdeg,
    exists_induce_sparse_of_isInducedSubgraphFree le_rfl le_rfl (by decide) (by simp)
      hT hrad hy_mem hy_dec hfree hω (by norm_num) hdeg⟩

end KeySparsification

/-! ### 5. Witnesses -/

section Witnesses

/-- Positive witness: in `pathGraph 3`, `{0}` is `(1 / 2)`-sparse to `{1, 2}` since vertex `0`
is adjacent to `1` and nonadjacent to `2`. -/
theorem isSparseTo_pathGraph_three :
    IsSparseTo (pathGraph 3) ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) (1 / 2) := by
  rw [isSparseTo_iff]; intro a ha; obtain rfl : a = 0 := Finset.mem_singleton.mp ha
  rw [show (({1, 2} : Finset (Fin 3)).filter ((pathGraph 3).Adj 0)).card = 1 by decide,
    show ({1, 2} : Finset (Fin 3)).card = 2 by decide]; norm_num

/-- Negative witness: in `pathGraph 3`, `{1}` is not `(1 / 2)`-sparse to `{0, 2}` since vertex `1`
is adjacent to both `0` and `2`. -/
theorem not_isSparseTo_pathGraph_three :
    ¬IsSparseTo (pathGraph 3) ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) (1 / 2) := by
  rw [isSparseTo_iff]; intro h; have h1 := h 1 (Finset.mem_singleton_self 1)
  rw [show (({0, 2} : Finset (Fin 3)).filter ((pathGraph 3).Adj 1)).card = 2 by decide,
    show ({0, 2} : Finset (Fin 3)).card = 2 by decide] at h1; norm_num at h1

/-- Negative witness: in `⊤ : SimpleGraph (Fin 3)`, `{0}` is not `(1 / 2)`-sparse to `{1, 2}`. -/
theorem not_isSparseTo_top_fin_three :
    ¬IsSparseTo (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
      (1 / 2) := by
  rw [isSparseTo_iff]; intro h; have h0 := h 0 (Finset.mem_singleton_self 0)
  rw [show (({1, 2} : Finset (Fin 3)).filter ((⊤ : SimpleGraph (Fin 3)).Adj 0)).card = 2 by decide,
    show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at h0; norm_num at h0

end Witnesses

end Papers.arxiv_2409_09397
