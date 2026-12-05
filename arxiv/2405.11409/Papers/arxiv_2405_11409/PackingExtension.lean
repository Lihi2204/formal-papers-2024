module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Papers.arxiv_2405_11409.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing Extension Across a Complete Join and Permutation Averaging

Formalization of the two core packing lower-bound lemmas from Luis Chahua and Juan Gutiérrez,
*On Tuza's Conjecture in Dense Graphs* (`arXiv:2405.11409`), proved under standard Lean axioms
on `SimpleGraph`.

## Main declarations

- `Papers.arxiv_2405_11409.exists_packing_of_complete_bipartite_join_mul`,
  `Papers.arxiv_2405_11409.exists_packing_of_complete_bipartite_join`,
  `Papers.arxiv_2405_11409.exists_packing_of_complete_bipartite_join_of_chromaticIndex_le`:
  extending a matching edge-coloring of $G[X]$ across a complete join between $X$ and $Y$ to an
  edge-disjoint triangle packing of size at least $\min\{1, |Y| / \chi'(G[X])\} |E(G[X])|$, with
  every triangle having two vertices in $X$ and one in $Y$.
- `Papers.arxiv_2405_11409.permFinset`: permutation action on `Finset V`, with `@[simp]`
  membership lemma `mem_permFinset_iff`.
- `Papers.arxiv_2405_11409.perm_sum_le_mul_maxEdgeDisjointTriangles`,
  `Papers.arxiv_2405_11409.le_maxEdgeDisjointTriangles_of_perm_sum`:
  permutation-averaging lower bound on `SimpleGraph.maxEdgeDisjointTriangles`.

## Source correspondence

- `\label{lemma:extendpacking}` (`intro.tex`, lines 62–79):
  `exists_packing_of_complete_bipartite_join`, `exists_packing_of_complete_bipartite_join_mul`,
  `exists_packing_of_complete_bipartite_join_of_chromaticIndex_le`.
- `\label{lemma:main}` (`intro.tex`, lines 89–94): `le_maxEdgeDisjointTriangles_of_perm_sum`,
  `perm_sum_le_mul_maxEdgeDisjointTriangles`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Extending matchings across a complete join (Lemma 2) -/

section ExtendPacking

private lemma sym2_eq_of_toFinset_eq {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α}
    (hd₁ : ¬ e₁.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have hne : a₁ ≠ b₁ := Sym2.mk_isDiag_iff.not.mp hd₁
  have hmem : ({a₁, b₁} : Finset α) = {a₂, b₂} := by simpa [Sym2.toFinset_mk_eq] using heq
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
    simpa using (hmem ▸ Finset.mem_insert_self a₁ {b₁} : a₁ ∈ ({a₂, b₂} : Finset α))
  have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
    simpa using (hmem ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁) :
      b₁ ∈ ({a₂, b₂} : Finset α))
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

private lemma prefix_sum_antitone_mul_le {k m : ℕ} (hm : m ≤ k) (g : Fin k → ℕ)
    (hg : Antitone g) :
    m * ∑ i : Fin k, g i ≤ k * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), g i := by
  let topM : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1 < m
  let botM : Finset (Fin k) := Finset.univ.filter fun i ↦ m ≤ i.1
  have hdisj : Disjoint topM botM := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega
  have hunion : topM ∪ botM = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      topM, botM]
    exact lt_or_ge i.1 m
  have hcard_top : #topM = m :=
    (Finset.card_bij (s := topM) (t := (Finset.univ : Finset (Fin m)))
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)).trans (Finset.card_fin m)
  have hcard_bot : #botM = k - m := by
    have htot : #topM + #botM = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  change m * ∑ i : Fin k, g i ≤ k * ∑ i ∈ topM, g i
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  rcases eq_or_lt_of_le hm with rfl | hm_lt
  · have hbot_empty : botM = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [show topM = Finset.univ by simpa [hbot_empty] using hunion]
  · let lastTop : Fin k := ⟨m - 1, by omega⟩
    have htop_ge : m * g lastTop ≤ ∑ i ∈ topM, g i := by
      simpa [hcard_top] using Finset.card_nsmul_le_sum topM g (g lastTop) fun i hi ↦
        hg (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (Finset.mem_filter.mp hi).2))
    have hbot_le : ∑ j ∈ botM, g j ≤ (k - m) * g lastTop := by
      simpa [hcard_bot] using Finset.sum_le_card_nsmul botM g (g lastTop) fun j hj ↦
        hg (Fin.le_iff_val_le_val.mpr (Nat.le_trans (Nat.sub_le m 1)
          (Finset.mem_filter.mp hj).2))
    rw [← hunion, Finset.sum_union hdisj, mul_add]
    have hmul_bot : m * ∑ j ∈ botM, g j ≤ (k - m) * ∑ i ∈ topM, g i :=
      calc m * ∑ j ∈ botM, g j ≤ m * ((k - m) * g lastTop) := Nat.mul_le_mul_left m hbot_le
        _ = (k - m) * (m * g lastTop) := by ring
        _ ≤ (k - m) * ∑ i ∈ topM, g i := Nat.mul_le_mul_left (k - m) htop_ge
    calc m * ∑ i ∈ topM, g i + m * ∑ j ∈ botM, g j
        ≤ m * ∑ i ∈ topM, g i + (k - m) * ∑ i ∈ topM, g i := Nat.add_le_add_left hmul_bot _
      _ = k * ∑ i ∈ topM, g i := by rw [← add_mul, Nat.add_sub_of_le hm]

/-- Natural-number multiplication-cleared form of the bipartite-join packing extension lemma. -/
theorem exists_packing_of_complete_bipartite_join_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧
      (∀ t ∈ P, #(t ∩ X) = 2 ∧ #(t ∩ Y) = 1) ∧
      min (chromaticIndex (G.induce (X : Set V))) #Y * #(G.induce (X : Set V)).edgeFinset ≤
        #P * chromaticIndex (G.induce (X : Set V)) := by
  let G' : SimpleGraph (X : Set V) := G.induce (X : Set V)
  let k : ℕ := chromaticIndex G'; let m : ℕ := min k #Y
  obtain ⟨M₀, hM₀_sub, hM₀_match, hM₀_disj, hM₀_union⟩ :=
    (chromaticIndex_le_iff_exists_disjoint_matchings G' k).mp le_rfl
  let ρ : Equiv.Perm (Fin k) := Fin.revPerm.trans (Tuple.sort (fun i : Fin k ↦ #(M₀ i)))
  let M : Fin k → Finset (Sym2 (X : Set V)) := fun i ↦ M₀ (ρ i)
  have hM_sub : ∀ i : Fin k, M i ⊆ G'.edgeFinset := fun i ↦ hM₀_sub (ρ i)
  have hM_match : ∀ (i : Fin k), ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ →
      Disjoint e₁.toFinset e₂.toFinset := fun i ↦ hM₀_match (ρ i)
  have hM_disj : Pairwise fun i j ↦ Disjoint (M i) (M j) :=
    fun _ _ hij ↦ hM₀_disj (ρ.injective.ne hij)
  have hM_union : Finset.univ.biUnion M = G'.edgeFinset := by
    rw [← hM₀_union]; ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨ρ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨ρ.symm j, by simpa using hj⟩⟩
  have hM_sum : ∑ i : Fin k, #(M i) = #G'.edgeFinset := by
    rw [← hM_union, Finset.card_biUnion (fun _ _ _ _ hij ↦ hM_disj hij)]
  have hanti : Antitone (fun i : Fin k ↦ #(M i)) := fun _ _ hij ↦
    Tuple.monotone_sort (fun r : Fin k ↦ #(M₀ r)) (Fin.rev_le_rev.mpr hij)
  have hm_le_Y : Fintype.card (Fin m) ≤ Fintype.card Y := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact Nat.min_le_right k #Y
  obtain ⟨vEmb⟩ := Function.Embedding.nonempty_of_card_le hm_le_Y
  let idx : Fin m → Fin k := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_left k #Y)⟩
  let valEmb : (X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let tri : Fin m → Sym2 (X : Set V) → Finset V :=
    fun j e ↦ insert (vEmb j).1 (e.toFinset.map valEmb)
  let S : Finset (Σ _ : Fin m, Sym2 (X : Set V)) := Finset.univ.sigma fun j : Fin m ↦ M (idx j)
  let P : Finset (Finset V) := S.image fun p ↦ tri p.1 p.2
  have htri_props : ∀ (j : Fin m) (e : Sym2 (X : Set V)), e ∈ M (idx j) →
      G.IsNClique 3 (tri j e) ∧ tri j e ∩ X = e.toFinset.map valEmb ∧
      tri j e ∩ Y = {(vEmb j).1} ∧ #(tri j e ∩ X) = 2 ∧ #(tri j e ∩ Y) = 1 := by
    intro j e heM
    have he_edge : e ∈ G'.edgeFinset := hM_sub (idx j) heM
    induction e using Sym2.ind with | _ u w =>
    have huw : G.Adj u.1 w.1 := G'.mem_edgeFinset.mp he_edge
    have hmap : s(u, w).toFinset.map valEmb = ({u.1, w.1} : Finset V) := by
      simp [Sym2.toFinset_mk_eq, valEmb]
    have htri_eq : tri j s(u, w) = {(vEmb j).1, u.1, w.1} := by
      change insert (vEmb j).1 (s(u, w).toFinset.map valEmb) = _; rw [hmap]
    have hvy_not_X : (vEmb j).1 ∉ X := Finset.disjoint_right.mp hdisj (vEmb j).2
    have hu_not_Y : u.1 ∉ Y := Finset.disjoint_left.mp hdisj u.2
    have hw_not_Y : w.1 ∉ Y := Finset.disjoint_left.mp hdisj w.2
    have h3 : G.IsNClique 3 (tri j s(u, w)) := by
      rw [htri_eq, SimpleGraph.is3Clique_triple_iff]
      exact ⟨(hadj u.1 u.2 _ (vEmb j).2).symm, (hadj w.1 w.2 _ (vEmb j).2).symm, huw⟩
    have hinterX : tri j s(u, w) ∩ X = {u.1, w.1} := by
      ext z; simp only [htri_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hzX⟩ ↦ hz.resolve_left (fun h ↦ hvy_not_X (h ▸ hzX)),
        fun hz ↦ ⟨Or.inr hz, hz.elim (fun h ↦ h ▸ u.2) (fun h ↦ h ▸ w.2)⟩⟩
    have hinterY : tri j s(u, w) ∩ Y = {(vEmb j).1} := by
      ext z; simp only [htri_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hzY⟩ ↦ hz.elim id (fun h ↦ False.elim
        (h.elim (fun hu ↦ hu_not_Y (hu ▸ hzY)) (fun hw ↦ hw_not_Y (hw ▸ hzY)))),
        fun hz ↦ ⟨Or.inl hz, hz ▸ (vEmb j).2⟩⟩
    have hcardX : #(tri j s(u, w) ∩ X) = 2 := by rw [hinterX, Finset.card_pair huw.ne]
    have hcardY : #(tri j s(u, w) ∩ Y) = 1 := by
      have htot : #(tri j s(u, w)) = #(tri j s(u, w) ∩ X) + #(tri j s(u, w) ∩ Y) := by
        conv_lhs =>
          rw [← Finset.inter_univ (tri j s(u, w)), ← hunion, Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)
      have h3c := h3.card_eq; omega
    exact ⟨h3, hinterX.trans hmap.symm, hinterY, hcardX, hcardY⟩
  have hinj : Set.InjOn (fun p : Σ _ : Fin m, Sym2 (X : Set V) ↦ tri p.1 p.2) S := by
    intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
    have hm₁ : p₁.2 ∈ M (idx p₁.1) := (Finset.mem_sigma.mp hp₁).2
    have hm₂ : p₂.2 ∈ M (idx p₂.1) := (Finset.mem_sigma.mp hp₂).2
    have hp1 := htri_props p₁.1 p₁.2 hm₁; have hp2 := htri_props p₂.1 p₂.2 hm₂
    have hy : ({(vEmb p₁.1).1} : Finset V) = {(vEmb p₂.1).1} := by
      rw [← hp1.2.2.1, heq, hp2.2.2.1]
    have hj : p₁.1 = p₂.1 := vEmb.injective (Subtype.ext (Finset.singleton_injective hy))
    have hto : p₁.2.toFinset = p₂.2.toFinset :=
      Finset.map_injective valEmb (by rw [← hp1.2.1, heq, hp2.2.1])
    have he : p₁.2 = p₂.2 :=
      sym2_eq_of_toFinset_eq (G'.not_isDiag_of_mem_edgeFinset (hM_sub (idx p₁.1) hm₁)) hto
    rcases p₁ with ⟨j₁, e₁⟩; rcases p₂ with ⟨j₂, e₂⟩; simp only at hj he; subst hj he; rfl
  refine ⟨P, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩, fun t ht ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    exact (htri_props p.1 p.2 (Finset.mem_sigma.mp hp).2).1
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨p₂, hp₂, rfl⟩
    have hm₁ : p₁.2 ∈ M (idx p₁.1) := (Finset.mem_sigma.mp hp₁).2
    have hm₂ : p₂.2 ∈ M (idx p₂.1) := (Finset.mem_sigma.mp hp₂).2
    have hp1 := htri_props p₁.1 p₁.2 hm₁; have hp2 := htri_props p₂.1 p₂.2 hm₂
    let I : Finset V := tri p₁.1 p₁.2 ∩ tri p₂.1 p₂.2
    have hI_split : #I = #(I ∩ X) + #(I ∩ Y) := by
      conv_lhs => rw [← Finset.inter_univ I, ← hunion, Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)
    have hIX : I ∩ X = (p₁.2.toFinset.map valEmb) ∩ (p₂.2.toFinset.map valEmb) := by
      rw [← hp1.2.1, ← hp2.2.1]; ext z; simp [I]
    have hIY : I ∩ Y = ({(vEmb p₁.1).1} : Finset V) ∩ {(vEmb p₂.1).1} := by
      rw [← hp1.2.2.1, ← hp2.2.2.1]; ext z; simp [I]
    by_cases hj : p₁.1 = p₂.1
    · have hdisj_e := hM_match (idx p₁.1) _ hm₁ _ (hj ▸ hm₂) (fun he ↦ hne (by rw [hj, he]))
      have hIX_empty : I ∩ X = ∅ := by
        rw [hIX, ← Finset.map_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj_e,
          Finset.map_empty]
      have hIY_le : #(I ∩ Y) ≤ 1 := by rw [hIY, hj, Finset.inter_self, Finset.card_singleton]
      change #I ≤ 1; rw [hI_split, hIX_empty, Finset.card_empty, zero_add]; exact hIY_le
    · have hv_ne : (vEmb p₁.1).1 ≠ (vEmb p₂.1).1 :=
        fun hv ↦ hj (vEmb.injective (Subtype.ext hv))
      have hIY_empty : I ∩ Y = ∅ := by simp [hIY, hv_ne]
      have hIX_le : #(I ∩ X) ≤ 1 := by
        by_contra! hgt
        have hsub₁ : I ∩ X ⊆ p₁.2.toFinset.map valEmb := hIX ▸ Finset.inter_subset_left
        have hsub₂ : I ∩ X ⊆ p₂.2.toFinset.map valEmb := hIX ▸ Finset.inter_subset_right
        have hc1 : #(p₁.2.toFinset.map valEmb) = 2 := hp1.2.1 ▸ hp1.2.2.2.1
        have hc2 : #(p₂.2.toFinset.map valEmb) = 2 := hp2.2.1 ▸ hp2.2.2.2.1
        have heq₁ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
        have heq₂ := Finset.eq_of_subset_of_card_le hsub₂ (by omega)
        have he := sym2_eq_of_toFinset_eq
          (G'.not_isDiag_of_mem_edgeFinset (hM_sub (idx p₁.1) hm₁))
          (Finset.map_injective valEmb (heq₁.symm.trans heq₂))
        exact Finset.disjoint_left.mp
          (hM_disj fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))) hm₁ (he ▸ hm₂)
      change #I ≤ 1; rw [hI_split, hIY_empty, Finset.card_empty, add_zero]; exact hIX_le
  · rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    have hp' := htri_props p.1 p.2 (Finset.mem_sigma.mp hp).2; exact ⟨hp'.2.2.2.1, hp'.2.2.2.2⟩
  · have hcardP : #P = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), #(M i) := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
      exact Finset.sum_bij (fun j _ ↦ idx j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hpref := prefix_sum_antitone_mul_le (Nat.min_le_left k #Y) (fun i ↦ #(M i)) hanti
    rwa [hM_sum, ← hcardP, mul_comm k #P] at hpref

/-- **Packing Extension Across a Complete Join**: if `{X, Y}` partitions `V` with all cross-edges
present in `G`, then `G` admits an edge-disjoint triangle packing `P` of size at least
`min 1 (#Y / chromaticIndex G[X]) * #E(G[X])` whose triangles each have `2` vertices in `X` and `1`
in `Y`. -/
theorem exists_packing_of_complete_bipartite_join {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧
      (∀ t ∈ P, #(t ∩ X) = 2 ∧ #(t ∩ Y) = 1) ∧
      min (1 : ℝ) ((#Y : ℝ) / (chromaticIndex (G.induce (X : Set V)) : ℝ)) *
        (#(G.induce (X : Set V)).edgeFinset : ℝ) ≤ (#P : ℝ) := by
  obtain ⟨P, hP, hparts, hmul⟩ := exists_packing_of_complete_bipartite_join_mul G hdisj hunion hadj
  refine ⟨P, hP, hparts, ?_⟩
  rcases Nat.eq_zero_or_pos (chromaticIndex (G.induce (X : Set V))) with hk0 | hk_pos
  · have hbot : G.induce (X : Set V) = ⊥ := (chromaticIndex_eq_zero_iff _).mp hk0
    rw [show #(G.induce (X : Set V)).edgeFinset = 0 by simp [hbot]]; simp
  · set k := chromaticIndex (G.induce (X : Set V))
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hmin_eq : min (1 : ℝ) ((#Y : ℝ) / (k : ℝ)) = ((min k #Y : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_min]; rcases le_total (k : ℝ) (#Y : ℝ) with hle | hge
      · rw [min_eq_left hle, div_self hkR.ne', min_eq_left ((one_le_div hkR).mpr hle)]
      · rw [min_eq_right hge, min_eq_right ((div_le_one hkR).mpr hge)]
    rw [hmin_eq, div_mul_eq_mul_div, div_le_iff₀ hkR]; exact_mod_cast hmul

/-- Division-free corollary of `exists_packing_of_complete_bipartite_join_mul` when
`chromaticIndex G[X] ≤ #Y`. -/
theorem exists_packing_of_complete_bipartite_join_of_chromaticIndex_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v)
    (hle : chromaticIndex (G.induce (X : Set V)) ≤ #Y) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧
      (∀ t ∈ P, #(t ∩ X) = 2 ∧ #(t ∩ Y) = 1) ∧
      #(G.induce (X : Set V)).edgeFinset ≤ #P := by
  obtain ⟨P, hP, hparts, hmul⟩ := exists_packing_of_complete_bipartite_join_mul G hdisj hunion hadj
  refine ⟨P, hP, hparts, ?_⟩
  rcases Nat.eq_zero_or_pos (chromaticIndex (G.induce (X : Set V))) with hk0 | hk_pos
  · have hbot : G.induce (X : Set V) = ⊥ := (chromaticIndex_eq_zero_iff _).mp hk0
    rw [show #(G.induce (X : Set V)).edgeFinset = 0 by simp [hbot]]; exact Nat.zero_le _
  · rw [Nat.min_eq_left hle, mul_comm #P _] at hmul; exact Nat.le_of_mul_le_mul_left hmul hk_pos

end ExtendPacking

/-! ### Permutation-averaging lower bound on triangle packings (Lemma 4) -/

section PermAveraging

/-- Image of a vertex finset `t` under a permutation `π : Equiv.Perm V`. -/
def permFinset {V : Type*} (π : Equiv.Perm V) (t : Finset V) : Finset V :=
  t.map π.toEmbedding

/-- Definitional expansion of `permFinset`. -/
theorem permFinset_def {V : Type*} (π : Equiv.Perm V) (t : Finset V) :
    permFinset π t = t.map π.toEmbedding := by
  unfold permFinset; rfl

/-- Membership characterization for `permFinset`. -/
@[simp, grind =]
theorem mem_permFinset_iff {V : Type*} {π : Equiv.Perm V} {t : Finset V} {v : V} :
    v ∈ permFinset π t ↔ π.symm v ∈ t := by
  simp [permFinset]

/-- Multiplication-cleared natural-number form of the permutation-averaging packing bound: for any
subset `T ⊆ G.cliqueFinset 3`, edge-disjoint triangle family `P'` in `G'`, and finite set of
permutations `perms`, the total coincidence count is at most
`#perms * G.maxEdgeDisjointTriangles`. -/
theorem perm_sum_le_mul_maxEdgeDisjointTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] {T P' : Finset (Finset V)}
    (hT : T ⊆ G.cliqueFinset 3) (hP' : G'.IsEdgeDisjointTriangleFamily P')
    (perms : Finset (Equiv.Perm V)) :
    (∑ t ∈ T, ∑ t' ∈ P', #(perms.filter fun π ↦ t = t'.map π.toEmbedding)) ≤
      #perms * G.maxEdgeDisjointTriangles := by
  let mapPerm (π : Equiv.Perm V) : Finset V ↪ Finset V :=
    ⟨fun t' ↦ t'.map π.toEmbedding, Finset.map_injective π.toEmbedding⟩
  let Q (π : Equiv.Perm V) : Finset (Finset V) := T ∩ P'.map (mapPerm π)
  have hQ_fam : ∀ π ∈ perms, G.IsEdgeDisjointTriangleFamily (Q π) := by
    intro π _
    rw [SimpleGraph.isEdgeDisjointTriangleFamily_iff]
    refine ⟨Finset.inter_subset_left.trans hT, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    rcases Finset.mem_map.mp (Finset.mem_inter.mp ht₁).2 with ⟨t₁', ht₁', rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_inter.mp ht₂).2 with ⟨t₂', ht₂', rfl⟩
    have hne' : t₁' ≠ t₂' := fun h ↦ hne (congrArg (mapPerm π) h)
    have hle := hP'.card_inter_le_one ht₁' ht₂' hne'
    change #(t₁'.map π.toEmbedding ∩ t₂'.map π.toEmbedding) ≤ 1
    rwa [← Finset.map_inter, Finset.card_map]
  have hQ_le : ∀ π ∈ perms, #(Q π) ≤ G.maxEdgeDisjointTriangles :=
    fun π hπ ↦ (hQ_fam π hπ).card_le_maxEdgeDisjointTriangles
  have hQ_card : ∀ π : Equiv.Perm V,
      #(Q π) = ∑ t ∈ T, ∑ t' ∈ P', if t = t'.map π.toEmbedding then 1 else 0 := by
    intro π
    rw [show Q π = T.filter (· ∈ P'.map (mapPerm π)) by ext x; simp [Q], Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : t ∈ P'.map (mapPerm π)
    · rcases Finset.mem_map.mp hmem with ⟨t₀, ht₀, heq⟩
      have hsum : (∑ t' ∈ P', if t = t'.map π.toEmbedding then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single t₀]
        · have heq' : t = t₀.map π.toEmbedding := heq.symm
          simp [heq']
        · intro t' _ hne
          have hneq : t ≠ t'.map π.toEmbedding := fun h ↦
            hne ((mapPerm π).injective (heq.trans h).symm)
          simp [hneq]
        · exact fun hnot ↦ (hnot ht₀).elim
      simp [hmem, hsum]
    · have hsum : (∑ t' ∈ P', if t = t'.map π.toEmbedding then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun t' ht' ↦ by
          have hneq : t ≠ t'.map π.toEmbedding := fun h ↦
            hmem (Finset.mem_map.mpr ⟨t', ht', h.symm⟩)
          simp [hneq]
      simp [hmem, hsum]
  have hswap : (∑ t ∈ T, ∑ t' ∈ P', #(perms.filter fun π ↦ t = t'.map π.toEmbedding)) =
      ∑ π ∈ perms, #(Q π) := by
    simp_rw [hQ_card, Finset.card_filter]
    conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  exact (Finset.sum_le_sum hQ_le).trans (by simp)

/-- **Permutation-Averaging Packing Bound**: for any graphs `G, G'` on `V`, any
`T ⊆ G.cliqueFinset 3`, any edge-disjoint triangle family `P'` in `G'`, and any nonempty
`perms : Finset (Equiv.Perm V)`, the expected coincidence count is at most
`G.maxEdgeDisjointTriangles`. -/
theorem le_maxEdgeDisjointTriangles_of_perm_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] {T P' : Finset (Finset V)}
    (hT : T ⊆ G.cliqueFinset 3) (hP' : G'.IsEdgeDisjointTriangleFamily P')
    {perms : Finset (Equiv.Perm V)} (hperms : perms.Nonempty) :
    ((∑ t ∈ T, ∑ t' ∈ P', #(perms.filter fun π ↦ t = t'.map π.toEmbedding) : ℕ) : ℝ) /
        (#perms : ℝ) ≤ (G.maxEdgeDisjointTriangles : ℝ) := by
  have hpos : (0 : ℝ) < (#perms : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hperms)
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast perm_sum_le_mul_maxEdgeDisjointTriangles G G' hT hP' perms

end PermAveraging

end Papers.arxiv_2405_11409
