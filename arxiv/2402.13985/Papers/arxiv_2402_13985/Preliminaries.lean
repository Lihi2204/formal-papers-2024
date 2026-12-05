module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Lines, Rings, and Subgraph Lower Bounds

This module proves the line-of-triangles, ring-of-triangles, and subgraph decomposition
preliminaries from Sections 2.1 and 2.3 of *On Distributed Computation of the Minimum Triangle
Edge Transversal* (`arXiv:2402.13985`).

## Main results

* `Papers.arxiv_2402_13985.card_cliqueFinset_le_mul_of_tet`,
  `Papers.arxiv_2402_13985.tet_double_count_eq`: triangle-edge double counting and its equality
  characterization.
* `Papers.arxiv_2402_13985.triangleLine_unique_mtet` (Claim 1, `clm:tria_line_opt`): for
  `m ≥ 1`, the `(2 * m)`-line of triangles has a unique MTET of cardinality `m`.
* `Papers.arxiv_2402_13985.triangleRing_mtets_explicit`,
  `Papers.arxiv_2402_13985.triangleRing_exactly_two_mtets` (Claim 2,
  `clm:ring_of_triangles_opt`): every `t`-ring of triangles (`t ≥ 4` even) has exactly two MTETs,
  each of cardinality `t / 2`.
* `Papers.arxiv_2402_13985.mtetNum_le_card_inter_of_subgraph` (Claim 6,
  `clm:sub_optimal_parts`) and
  `Papers.arxiv_2402_13985.sum_mtetNum_le_card_of_disjoint_subgraphs` (Claim 7,
  `clm:tria_edge_lower_bound`): subgraph and edge-disjoint decomposition lower bounds.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Sections 2.1 and 2.3.
-/

public section

namespace Papers.arxiv_2402_13985

open SimpleGraph

/-! ### Double-counting helpers -/

section DoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every edge in `S` covers at most `k` triangles of `G`, then
`(G.cliqueFinset 3).card ≤ k * S.card` whenever `S` is a triangle edge transversal of `G`. -/
theorem card_cliqueFinset_le_mul_of_tet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} {k : ℕ} (hS : IsTriangleEdgeTransversal G S)
    (hcov : ∀ e ∈ S, ((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card ≤ k) :
    (G.cliqueFinset 3).card ≤ k * S.card := by
  have hsub : G.cliqueFinset 3 ⊆
      S.biUnion fun e => (G.cliqueFinset 3).filter (EdgeCoversTriangle e) := by
    intro t ht
    obtain ⟨e, heS, hecov⟩ := (isTriangleEdgeTransversal_iff_finset.mp hS).2 t ht
    exact Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_filter.mpr ⟨ht, hecov⟩⟩
  calc (G.cliqueFinset 3).card
      ≤ (S.biUnion fun e => (G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ S, ((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, k := Finset.sum_le_sum hcov
    _ = S.card * k := by simp
    _ = k * S.card := Nat.mul_comm _ _

/-- Equality characterization in `card_cliqueFinset_le_mul_of_tet`: if every edge in `S` covers
at most `k` triangles and `(G.cliqueFinset 3).card = k * S.card`, then every edge in `S` covers
exactly `k` triangles and no two distinct edges in `S` cover the same triangle. -/
theorem tet_double_count_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} {k : ℕ} (hS : IsTriangleEdgeTransversal G S)
    (hcov : ∀ e ∈ S, ((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card ≤ k)
    (heq : (G.cliqueFinset 3).card = k * S.card) :
    (∀ e ∈ S, ((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card = k) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ t ∈ G.cliqueFinset 3,
      ¬ (EdgeCoversTriangle e₁ t ∧ EdgeCoversTriangle e₂ t)) := by
  let f : Sym2 V → Finset (Finset V) := fun e => (G.cliqueFinset 3).filter (EdgeCoversTriangle e)
  have hsub : G.cliqueFinset 3 ⊆ S.biUnion f := by
    intro t ht
    obtain ⟨e, heS, hecov⟩ := (isTriangleEdgeTransversal_iff_finset.mp hS).2 t ht
    exact Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_filter.mpr ⟨ht, hecov⟩⟩
  have hsub_rev : S.biUnion f ⊆ G.cliqueFinset 3 := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨e, _, hte⟩
    exact (Finset.mem_filter.mp hte).1
  have hbiU_eq : S.biUnion f = G.cliqueFinset 3 := Finset.Subset.antisymm hsub_rev hsub
  have hle1 : (S.biUnion f).card ≤ ∑ e ∈ S, (f e).card := Finset.card_biUnion_le
  have hle2 : ∑ e ∈ S, (f e).card ≤ ∑ _e ∈ S, k := Finset.sum_le_sum hcov
  have hsum_k : ∑ _e ∈ S, k = k * S.card := by simp [Nat.mul_comm]
  have hsum_eq : ∑ e ∈ S, (f e).card = ∑ _e ∈ S, k := by
    rw [hbiU_eq, heq] at hle1
    omega
  have hcard_eq : (S.biUnion f).card = ∑ e ∈ S, (f e).card := by
    rw [hbiU_eq, heq, hsum_eq, hsum_k]
  constructor
  · intro e heS
    by_contra hne
    have hlt : (f e).card < k := lt_of_le_of_ne (hcov e heS) hne
    have hsum_lt : ∑ x ∈ S, (f x).card < ∑ _x ∈ S, k :=
      Finset.sum_lt_sum hcov ⟨e, heS, hlt⟩
    omega
  · intro e₁ he₁ e₂ he₂ hne t ht ⟨hc₁, hc₂⟩
    have ht1 : t ∈ f e₁ := Finset.mem_filter.mpr ⟨ht, hc₁⟩
    have ht2 : t ∈ f e₂ := Finset.mem_filter.mpr ⟨ht, hc₂⟩
    have hrest_sub : S.biUnion f = (f e₁ ∪ f e₂) ∪ ((S.erase e₁).erase e₂).biUnion f := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨e, heS, hxe⟩
        by_cases h1 : e = e₁
        · exact Or.inl (Or.inl (h1 ▸ hxe))
        · by_cases h2 : e = e₂
          · exact Or.inl (Or.inr (h2 ▸ hxe))
          · exact Or.inr ⟨e, ⟨h2, h1, heS⟩, hxe⟩
      · rintro ((hx | hx) | ⟨e, ⟨_, _, heS⟩, hx⟩)
        · exact ⟨e₁, he₁, hx⟩
        · exact ⟨e₂, he₂, hx⟩
        · exact ⟨e, heS, hx⟩
    have hinter_pos : 0 < (f e₁ ∩ f e₂).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr ⟨ht1, ht2⟩⟩
    have hunion_lt : (f e₁ ∪ f e₂).card < (f e₁).card + (f e₂).card := by
      have := Finset.card_union_add_card_inter (f e₁) (f e₂)
      omega
    have hsum_split : ∑ e ∈ S, (f e).card =
        (f e₁).card + (f e₂).card + ∑ e ∈ (S.erase e₁).erase e₂, (f e).card := by
      have he₂' : e₂ ∈ S.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, he₂⟩
      rw [← Finset.add_sum_erase S (fun e => (f e).card) he₁,
        ← Finset.add_sum_erase (S.erase e₁) (fun e => (f e).card) he₂', add_assoc]
    have hlt_total : (S.biUnion f).card < ∑ e ∈ S, (f e).card := by
      rw [hrest_sub, hsum_split]
      calc ((f e₁ ∪ f e₂) ∪ ((S.erase e₁).erase e₂).biUnion f).card
          ≤ (f e₁ ∪ f e₂).card + (((S.erase e₁).erase e₂).biUnion f).card :=
            Finset.card_union_le _ _
        _ < ((f e₁).card + (f e₂).card) + (((S.erase e₁).erase e₂).biUnion f).card :=
            Nat.add_lt_add_right hunion_lt _
        _ ≤ ((f e₁).card + (f e₂).card) + ∑ e ∈ (S.erase e₁).erase e₂, (f e).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    omega

end DoubleCounting

/-! ### Claim 1: Unique MTET in a `t`-line of triangles (`clm:tria_line_opt`) -/

section TriangleLine

private def lineLowerTri (m : ℕ) (i : Fin m) : Finset (Bool × Fin (m + 1)) :=
  {(false, ⟨i.val, by omega⟩), (false, ⟨i.val + 1, by omega⟩), (true, ⟨i.val + 1, by omega⟩)}

private def lineUpperTri (m : ℕ) (i : Fin m) : Finset (Bool × Fin (m + 1)) :=
  {(false, ⟨i.val, by omega⟩), (true, ⟨i.val, by omega⟩), (true, ⟨i.val + 1, by omega⟩)}

private lemma lineLowerTri_isNClique (m : ℕ) (i : Fin m) :
    (triangleLine m).IsNClique 3 (lineLowerTri m i) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [lineLowerTri, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | simp
  · unfold lineLowerTri
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp [Fin.ext_iff]

private lemma lineUpperTri_isNClique (m : ℕ) (i : Fin m) :
    (triangleLine m).IsNClique 3 (lineUpperTri m i) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [lineUpperTri, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | simp
  · unfold lineUpperTri
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]
    · simp

private lemma triangleLine_tri_cases {m : ℕ} {t : Finset (Bool × Fin (m + 1))}
    (ht : (triangleLine m).IsNClique 3 t) :
    (∃ i : Fin m, t = lineLowerTri m i) ∨ (∃ i : Fin m, t = lineUpperTri m i) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.2
  have h1 : (triangleLine m).Adj x y := ht.1 (by simp) (by simp) hxy
  have h2 : (triangleLine m).Adj x z := ht.1 (by simp) (by simp) hxz
  have h3 : (triangleLine m).Adj y z := ht.1 (by simp) (by simp) hyz
  rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩; rcases z with ⟨bz, iz⟩
  cases bx <;> cases by_ <;> cases bz <;>
    simp only [triangleLine_adj_false_false, triangleLine_adj_true_true,
      triangleLine_adj_false_true, triangleLine_adj_true_false] at h1 h2 h3
  · omega
  · rcases h1 with h1 | h1
    · have hi : ix.val < m := by omega
      left; refine ⟨⟨ix.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iy.val < m := by omega
      left; refine ⟨⟨iy.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · rcases h2 with h2 | h2
    · have hi : ix.val < m := by omega
      left; refine ⟨⟨ix.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iz.val < m := by omega
      left; refine ⟨⟨iz.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · rcases h3 with h3 | h3
    · have hi : iy.val < m := by omega
      right; refine ⟨⟨iy.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iz.val < m := by omega
      right; refine ⟨⟨iz.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · rcases h3 with h3 | h3
    · have hi : iy.val < m := by omega
      left; refine ⟨⟨iy.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iz.val < m := by omega
      left; refine ⟨⟨iz.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · rcases h2 with h2 | h2
    · have hi : ix.val < m := by omega
      right; refine ⟨⟨ix.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iz.val < m := by omega
      right; refine ⟨⟨iz.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · rcases h1 with h1 | h1
    · have hi : ix.val < m := by omega
      right; refine ⟨⟨ix.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
    · have hi : iy.val < m := by omega
      right; refine ⟨⟨iy.val, hi⟩, ?_⟩
      ext ⟨b, k⟩
      simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      cases b <;> simp <;> omega
  · omega

private lemma lineLowerTri_ne_lineUpperTri {m : ℕ} (i j : Fin m) :
    lineLowerTri m i ≠ lineUpperTri m j := by
  intro h
  have h1 : ((lineLowerTri m i).filter (fun p => p.1 = false)).card =
      ((lineUpperTri m j).filter (fun p => p.1 = false)).card := by rw [h]
  have hc1 : ((lineLowerTri m i).filter (fun p => p.1 = false)).card = 2 := by
    have : (lineLowerTri m i).filter (fun p => p.1 = false) =
        {(false, ⟨i.val, by omega⟩), (false, ⟨i.val + 1, by omega⟩)} := by
      ext ⟨b, k⟩
      cases b <;> simp [lineLowerTri]
    rw [this, Finset.card_pair]
    simp [Fin.ext_iff]
  have hc2 : ((lineUpperTri m j).filter (fun p => p.1 = false)).card = 1 := by
    have : (lineUpperTri m j).filter (fun p => p.1 = false) = {(false, ⟨j.val, by omega⟩)} := by
      ext ⟨b, k⟩
      cases b <;> simp [lineUpperTri]
    rw [this, Finset.card_singleton]
  omega

private lemma lineLowerTri_injective (m : ℕ) : Function.Injective (lineLowerTri m) := by
  intro i j h
  have h1 : ((true, ⟨i.val + 1, by omega⟩) : Bool × Fin (m + 1)) ∈ lineLowerTri m j := by
    rw [← h]; simp [lineLowerTri]
  simp only [lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.true_eq_false, false_and, false_or, true_and, Fin.ext_iff] at h1
  exact Fin.ext (by omega)

private lemma lineUpperTri_injective (m : ℕ) : Function.Injective (lineUpperTri m) := by
  intro i j h
  have h1 : ((false, ⟨i.val, by omega⟩) : Bool × Fin (m + 1)) ∈ lineUpperTri m j := by
    rw [← h]; simp [lineUpperTri]
  simp only [lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, false_and, or_false, true_and, Fin.ext_iff] at h1
  exact Fin.ext h1

/-- The `(2 * m)`-line of triangles has exactly `2 * m` triangles. -/
theorem card_cliqueFinset_triangleLine (m : ℕ) :
    ((triangleLine m).cliqueFinset 3).card = 2 * m := by
  have heq : (triangleLine m).cliqueFinset 3 =
      Finset.univ.image (lineLowerTri m) ∪ Finset.univ.image (lineUpperTri m) := by
    ext t
    simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro ht
      rcases triangleLine_tri_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact lineLowerTri_isNClique m i
      · exact lineUpperTri_isNClique m i
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (lineLowerTri_injective m),
      Finset.card_image_of_injective _ (lineUpperTri_injective m), Finset.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨j, _, hj⟩
    exact lineLowerTri_ne_lineUpperTri i j hj.symm

/-- `triangleLineOptSet m` has cardinality `m`. -/
theorem card_triangleLineOptSet (m : ℕ) : (triangleLineOptSet m).card = m := by
  calc (triangleLineOptSet m).card
      = (Finset.univ : Finset (Fin m)).card := by
          symm
          refine Finset.card_bij
            (fun (i : Fin m) _ =>
              s(((false : Bool), ⟨i.val, by omega⟩), ((true : Bool), ⟨i.val + 1, by omega⟩)))
            (fun i _ => mem_triangleLineOptSet_iff.mpr ⟨i, rfl⟩)
            (fun i _ j _ h => by
              simp only [Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, Bool.false_eq_true, false_and,
                or_false] at h
              exact Fin.ext h.1.2)
            (fun e he => by
              obtain ⟨i, rfl⟩ := mem_triangleLineOptSet_iff.mp he
              exact ⟨i, Finset.mem_univ i, rfl⟩)
    _ = m := Finset.card_fin m

/-- `triangleLineOptSet m` is a triangle edge transversal of `triangleLine m`. -/
theorem triangleLineOptSet_isTET (m : ℕ) :
    IsTriangleEdgeTransversal (triangleLine m) (triangleLineOptSet m) := by
  rw [isTriangleEdgeTransversal_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := mem_triangleLineOptSet_iff.mp he
    simp
  · intro t ht
    rcases triangleLine_tri_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨s((false, ⟨i.val, by omega⟩), (true, ⟨i.val + 1, by omega⟩)),
        mem_triangleLineOptSet_iff.mpr ⟨i, rfl⟩, ?_⟩
      simp [lineLowerTri]
    · refine ⟨s((false, ⟨i.val, by omega⟩), (true, ⟨i.val + 1, by omega⟩)),
        mem_triangleLineOptSet_iff.mpr ⟨i, rfl⟩, ?_⟩
      simp [lineUpperTri]

private lemma triangleLine_edge_cov_card {m : ℕ} {e : Sym2 (Bool × Fin (m + 1))}
    (he : e ∈ (triangleLine m).edgeSet) :
    (((triangleLine m).cliqueFinset 3).filter (EdgeCoversTriangle e)).card ≤ 2 ∧
    ((((triangleLine m).cliqueFinset 3).filter (EdgeCoversTriangle e)).card = 2 →
      (∃ i : Fin m, e = s((false, ⟨i.val, by omega⟩), (true, ⟨i.val + 1, by omega⟩))) ∨
      (∃ i : Fin (m + 1), 0 < i.val ∧ i.val < m ∧ e = s((false, i), (true, i)))) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩
    have hadj : (triangleLine m).Adj (bx, ix) (by_, iy) := he
    have hsplit : ∀ (p : Finset (Bool × Fin (m + 1)) → Prop) [DecidablePred p],
        (((triangleLine m).cliqueFinset 3).filter p).card =
          (Finset.univ.filter (fun i : Fin m => p (lineLowerTri m i))).card +
          (Finset.univ.filter (fun i : Fin m => p (lineUpperTri m i))).card := by
      intro p _
      have heq : (triangleLine m).cliqueFinset 3 =
          Finset.univ.image (lineLowerTri m) ∪ Finset.univ.image (lineUpperTri m) := by
        ext t
        simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun ht => by
            rcases triangleLine_tri_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · exact Or.inl ⟨i, rfl⟩
            · exact Or.inr ⟨i, rfl⟩,
          by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [lineLowerTri_isNClique m i,
            lineUpperTri_isNClique m i]⟩
      rw [heq, Finset.filter_union, Finset.card_union_of_disjoint]
      · rw [Finset.filter_image, Finset.filter_image,
          Finset.card_image_of_injective _ (lineLowerTri_injective m),
          Finset.card_image_of_injective _ (lineUpperTri_injective m)]
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht1).1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht2).1 with ⟨j, _, hj⟩
        exact lineLowerTri_ne_lineUpperTri i j hj.symm
    rw [hsplit]
    cases bx <;> cases by_ <;>
      simp only [triangleLine_adj_false_false, triangleLine_adj_true_true,
        triangleLine_adj_false_true, triangleLine_adj_true_false] at hadj
    · have hup : (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((false, ix), (false, iy)) (lineUpperTri m i)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.false_eq_true, false_and, or_false, true_and, Fin.ext_iff, Finset.notMem_empty,
          iff_false, not_and]
        omega
      have hlo : (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((false, ix), (false, iy)) (lineLowerTri m i)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.false_eq_true, false_and, or_false, true_and, Fin.ext_iff] at ha hb
        exact Fin.ext (by omega)
      rw [hup, Finset.card_empty]
      exact ⟨by omega, fun h => by omega⟩
    · rcases hadj with hEq | hSucc
      · have hix_eq : ix = iy := Fin.ext hEq
        subst hix_eq
        have hlo : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((false, ix), (true, ix)) (lineLowerTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        have hup : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((false, ix), (true, ix)) (lineUpperTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        refine ⟨by omega, fun h2 => ?_⟩
        right
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((false, ix), (true, ix)) (lineLowerTri m i)).card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((false, ix), (true, ix)) (lineUpperTri m i)).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineLowerTri, lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
          Fin.ext_iff] at ha hb
        exact ⟨ix, by omega, by omega, rfl⟩
      · have hi : ix.val < m := by omega
        have hlo : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((false, ix), (true, iy)) (lineLowerTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        have hup : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((false, ix), (true, iy)) (lineUpperTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        refine ⟨by omega, fun _ => Or.inl ⟨⟨ix.val, hi⟩, ?_⟩⟩
        have hiy_eq : iy = ⟨ix.val + 1, by omega⟩ := Fin.ext hSucc.symm
        rw [hiy_eq]
    · rcases hadj with hEq | hSucc
      · have hiy_eq : iy = ix := Fin.ext hEq
        subst hiy_eq
        have hlo : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((true, iy), (false, iy)) (lineLowerTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        have hup : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((true, iy), (false, iy)) (lineUpperTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        refine ⟨by omega, fun h2 => ?_⟩
        right
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((true, iy), (false, iy)) (lineLowerTri m i)).card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((true, iy), (false, iy)) (lineUpperTri m i)).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineLowerTri, lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
          Fin.ext_iff] at ha hb
        exact ⟨iy, by omega, by omega, Sym2.eq_swap⟩
      · have hi : iy.val < m := by omega
        have hlo : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((true, ix), (false, iy)) (lineLowerTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        have hup : (Finset.univ.filter fun i : Fin m =>
            EdgeCoversTriangle s((true, ix), (false, iy)) (lineUpperTri m i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
            lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, false_or, or_false, true_and,
            Fin.ext_iff] at ha hb
          exact Fin.ext (by omega)
        refine ⟨by omega, fun _ => Or.inl ⟨⟨iy.val, hi⟩, ?_⟩⟩
        have hix_eq : ix = ⟨iy.val + 1, by omega⟩ := Fin.ext hSucc.symm
        rw [hix_eq, Sym2.eq_swap]
    · have hlo : (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((true, ix), (true, iy)) (lineLowerTri m i)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineLowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.true_eq_false, false_and, false_or, true_and, Fin.ext_iff, Finset.notMem_empty,
          iff_false, not_and]
        omega
      have hup : (Finset.univ.filter fun i : Fin m =>
          EdgeCoversTriangle s((true, ix), (true, iy)) (lineUpperTri m i)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeCoversTriangle_mk_iff,
          lineUpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.true_eq_false, false_and, false_or, true_and, Fin.ext_iff] at ha hb
        exact Fin.ext (by omega)
      rw [hlo, Finset.card_empty]
      exact ⟨by omega, fun h => by omega⟩

/-- **Claim 1 (`clm:tria_line_opt`)**: In a `(2 * m)`-line of triangles (`m ≥ 1`), there exists a
unique MTET, namely `triangleLineOptSet m`, and its cardinality is `m = (2 * m) / 2`. -/
theorem triangleLine_unique_mtet (m : ℕ) :
    (∀ S : Finset (Sym2 (Bool × Fin (m + 1))),
      IsMinTriangleEdgeTransversal (triangleLine m) S ↔ S = triangleLineOptSet m) ∧
    mtetNum (triangleLine m) = m := by
  have hopt_tet : IsTriangleEdgeTransversal (triangleLine m) (triangleLineOptSet m) :=
    triangleLineOptSet_isTET m
  have hopt_card : (triangleLineOptSet m).card = m := card_triangleLineOptSet m
  have hlb : ∀ S, IsTriangleEdgeTransversal (triangleLine m) S → m ≤ S.card := by
    intro S hS
    have h2m : ((triangleLine m).cliqueFinset 3).card ≤ 2 * S.card :=
      card_cliqueFinset_le_mul_of_tet hS fun e heS =>
        (triangleLine_edge_cov_card (hS.subset_edgeSet e heS)).1
    rw [card_cliqueFinset_triangleLine m] at h2m
    omega
  have hmtet : mtetNum (triangleLine m) = m := by
    apply le_antisymm
    · calc mtetNum (triangleLine m) ≤ (triangleLineOptSet m).card := mtetNum_le_card hopt_tet
        _ = m := hopt_card
    · obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal (triangleLine m)
      calc m ≤ S.card := hlb S hS.isTET
        _ = mtetNum (triangleLine m) := hcard
  refine ⟨fun S => ?_, hmtet⟩
  rw [isMinTriangleEdgeTransversal_iff_card_eq, hmtet]
  constructor
  · rintro ⟨hS, hcard⟩
    have h2m : ((triangleLine m).cliqueFinset 3).card = 2 * S.card := by
      rw [card_cliqueFinset_triangleLine m, hcard]
    obtain ⟨heach, hdisj⟩ := tet_double_count_eq hS
      (fun e heS => (triangleLine_edge_cov_card (hS.subset_edgeSet e heS)).1) h2m
    have hdiag : ∀ k (hk : k < m),
        s(((false : Bool), (⟨k, by omega⟩ : Fin (m + 1))),
          ((true : Bool), (⟨k + 1, by omega⟩ : Fin (m + 1)))) ∈ S := by
      intro k
      induction k with
      | zero =>
        intro hk
        have htri : lineUpperTri m ⟨0, hk⟩ ∈ (triangleLine m).cliqueFinset 3 :=
          SimpleGraph.mem_cliqueFinset_iff.mpr (lineUpperTri_isNClique m ⟨0, hk⟩)
        obtain ⟨e, heS, hecov⟩ := (isTriangleEdgeTransversal_iff_finset.mp hS).2 _ htri
        rcases (triangleLine_edge_cov_card (hS.subset_edgeSet e heS)).2 (heach e heS) with
          ⟨i, rfl⟩ | ⟨i, hi0, _, rfl⟩
        · simp only [edgeCoversTriangle_mk_iff, lineUpperTri, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            false_and, false_or, or_false, true_and, Fin.ext_iff] at hecov
          have hi0 : i.val = 0 := by omega
          have hpair :
              s(((false : Bool), (⟨i.val, by omega⟩ : Fin (m + 1))),
                ((true : Bool), (⟨i.val + 1, by omega⟩ : Fin (m + 1)))) =
              s(((false : Bool), (⟨0, by omega⟩ : Fin (m + 1))),
                ((true : Bool), (⟨1, by omega⟩ : Fin (m + 1)))) := by
            congr 1
            · exact Prod.ext rfl (Fin.ext hi0)
            · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
          exact hpair ▸ heS
        · exfalso
          simp only [edgeCoversTriangle_mk_iff, lineUpperTri, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            false_and, false_or, or_false, true_and, Fin.ext_iff] at hecov
          omega
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have htri : lineUpperTri m ⟨k + 1, hk⟩ ∈ (triangleLine m).cliqueFinset 3 :=
          SimpleGraph.mem_cliqueFinset_iff.mpr (lineUpperTri_isNClique m ⟨k + 1, hk⟩)
        obtain ⟨e, heS, hecov⟩ := (isTriangleEdgeTransversal_iff_finset.mp hS).2 _ htri
        rcases (triangleLine_edge_cov_card (hS.subset_edgeSet e heS)).2 (heach e heS) with
          ⟨i, rfl⟩ | ⟨i, hi0, _, rfl⟩
        · simp only [edgeCoversTriangle_mk_iff, lineUpperTri, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            false_and, false_or, or_false, true_and, Fin.ext_iff] at hecov
          have hik : i.val = k + 1 := by omega
          have hpair :
              s(((false : Bool), (⟨i.val, by omega⟩ : Fin (m + 1))),
                ((true : Bool), (⟨i.val + 1, by omega⟩ : Fin (m + 1)))) =
              s(((false : Bool), (⟨k + 1, by omega⟩ : Fin (m + 1))),
                ((true : Bool), (⟨k + 2, by omega⟩ : Fin (m + 1)))) := by
            congr 1
            · exact Prod.ext rfl (Fin.ext hik)
            · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
          exact hpair ▸ heS
        · exfalso
          simp only [edgeCoversTriangle_mk_iff, lineUpperTri, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
            false_and, false_or, or_false, true_and, Fin.ext_iff] at hecov
          have hik : i.val = k + 1 := by omega
          have hlo_tri : lineLowerTri m ⟨k, by omega⟩ ∈ (triangleLine m).cliqueFinset 3 :=
            SimpleGraph.mem_cliqueFinset_iff.mpr (lineLowerTri_isNClique m ⟨k, by omega⟩)
          have hne :
              s(((false : Bool), (⟨k, by omega⟩ : Fin (m + 1))),
                ((true : Bool), (⟨k + 1, by omega⟩ : Fin (m + 1)))) ≠
              s(((false : Bool), i), ((true : Bool), i)) := by
            simp only [ne_eq, Sym2.eq_iff, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
              false_and, or_false, true_and, Fin.ext_iff]
            omega
          refine hdisj _ hprev _ heS hne _ hlo_tri ⟨?_, ?_⟩
          · simp [lineLowerTri]
          · simp only [edgeCoversTriangle_mk_iff, lineLowerTri, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
              false_and, false_or, or_false, true_and, Fin.ext_iff]
            omega
    have hsub : triangleLineOptSet m ⊆ S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hdiag i.val i.isLt
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hopt_card])).symm
  · rintro rfl
    exact ⟨hopt_tet, hopt_card⟩

end TriangleLine

/-! ### Claim 2: Exactly two MTETs in a `t`-ring of triangles (`clm:ring_of_triangles_opt`) -/

section TriangleRing

private lemma edge_eq_of_covers_two_distinct_triangles {V : Type*}
    {G : SimpleGraph V} {t₁ t₂ : Finset V} (h₁ : G.IsNClique 3 t₁) (h₂ : G.IsNClique 3 t₂)
    (hne : t₁ ≠ t₂) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hc₁₁ : EdgeCoversTriangle e₁ t₁) (hc₁₂ : EdgeCoversTriangle e₁ t₂)
    (hc₂₁ : EdgeCoversTriangle e₂ t₁) (hc₂₂ : EdgeCoversTriangle e₂ t₂) : e₁ = e₂ := by
  classical
  have ht₁_card : t₁.card = 3 := h₁.2
  have ht₂_card : t₂.card = 3 := h₂.2
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.ne_of_adj he₁
      have hcd : c ≠ d := G.ne_of_adj he₂
      have ⟨ha₁, hb₁⟩ := edgeCoversTriangle_mk_iff.mp hc₁₁
      have ⟨ha₂, hb₂⟩ := edgeCoversTriangle_mk_iff.mp hc₁₂
      have ⟨hc₁, hd₁⟩ := edgeCoversTriangle_mk_iff.mp hc₂₁
      have ⟨hc₂, hd₂⟩ := edgeCoversTriangle_mk_iff.mp hc₂₂
      have hinter_le : (t₁ ∩ t₂).card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hle1 : (t₁ ∩ t₂).card ≤ t₁.card := Finset.card_le_card Finset.inter_subset_left
        have hle2 : (t₁ ∩ t₂).card ≤ t₂.card := Finset.card_le_card Finset.inter_subset_right
        have heq1 : t₁ ∩ t₂ = t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : t₁ ∩ t₂ = t₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne (heq1.symm.trans heq2)
      have hab_sub : ({a, b} : Finset V) ⊆ t₁ ∩ t₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have hab_eq : ({a, b} : Finset V) = t₁ ∩ t₂ :=
        Finset.eq_of_subset_of_card_le hab_sub (by rw [Finset.card_pair hab]; omega)
      have hc_ab : c ∈ ({a, b} : Finset V) := hab_eq ▸ Finset.mem_inter.mpr ⟨hc₁, hc₂⟩
      have hd_ab : d ∈ ({a, b} : Finset V) := hab_eq ▸ Finset.mem_inter.mpr ⟨hd₁, hd₂⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_ab hd_ab
      rcases hc_ab with rfl | rfl <;> rcases hd_ab with rfl | rfl
      · exact (hcd rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hcd rfl).elim

private lemma fin_three_nonconsec {t : ℕ} (ht : 4 ≤ t) (a b c : Fin t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((a.val + 1) % t ≠ b.val ∧ (b.val + 1) % t ≠ a.val) ∨
    ((a.val + 1) % t ≠ c.val ∧ (c.val + 1) % t ≠ a.val) ∨
    ((b.val + 1) % t ≠ c.val ∧ (c.val + 1) % t ≠ b.val) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  by_contra h
  push Not at h
  have hadj : ∀ x y : ℕ, x < t → y < t → ((x + 1) % t = y ∨ (y + 1) % t = x) →
      x + 1 = y ∨ y + 1 = x ∨ (x + 1 = t ∧ y = 0) ∨ (y + 1 = t ∧ x = 0) := by
    intro x y hx hy hxy
    rcases hxy with hxy | hxy
    · by_cases hlt : x + 1 < t
      · rw [Nat.mod_eq_of_lt hlt] at hxy; left; exact hxy
      · have hx' : x + 1 = t := by omega
        rw [hx', Nat.mod_self] at hxy; right; right; left; exact ⟨hx', hxy.symm⟩
    · by_cases hlt : y + 1 < t
      · rw [Nat.mod_eq_of_lt hlt] at hxy; right; left; exact hxy
      · have hy' : y + 1 = t := by omega
        rw [hy', Nat.mod_self] at hxy; right; right; right; exact ⟨hy', hxy.symm⟩
  have p1 : (a.val + 1) % t = b.val ∨ (b.val + 1) % t = a.val := by
    by_cases h' : (a.val + 1) % t = b.val
    · exact Or.inl h'
    · exact Or.inr (h.1 h')
  have p2 : (a.val + 1) % t = c.val ∨ (c.val + 1) % t = a.val := by
    by_cases h' : (a.val + 1) % t = c.val
    · exact Or.inl h'
    · exact Or.inr (h.2.1 h')
  have p3 : (b.val + 1) % t = c.val ∨ (c.val + 1) % t = b.val := by
    by_cases h' : (b.val + 1) % t = c.val
    · exact Or.inl h'
    · exact Or.inr (h.2.2 h')
  have q1 := hadj a.val b.val ha hb p1
  have q2 := hadj a.val c.val ha hc p2
  have q3 := hadj b.val c.val hb hc p3
  omega

private lemma mod_succ_ne_self {t : ℕ} (ht : 4 ≤ t) {x : ℕ} (hx : x < t) :
    (x + 1) % t ≠ x := by
  by_cases h : x + 1 < t
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : x + 1 = t := by omega
    rw [this, Nat.mod_self]; omega

private lemma mod_add_two_ne_self {t : ℕ} (ht : 4 ≤ t) {x : ℕ} (hx : x < t) :
    (x + 2) % t ≠ x := by
  by_cases h : x + 2 < t
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hlt : x + 2 - t < t := by omega
    have heq : (x + 2) % t = x + 2 - t := by
      calc (x + 2) % t = ((x + 2 - t) + t) % t := by congr 1; omega
        _ = x + 2 - t := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [heq]; omega

private lemma mod_add_three_ne_self {t : ℕ} (ht : 4 ≤ t) {x : ℕ} (hx : x < t) :
    (x + 3) % t ≠ x := by
  by_cases h : x + 3 < t
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hlt : x + 3 - t < t := by omega
    have heq : (x + 3) % t = x + 3 - t := by
      calc (x + 3) % t = ((x + 3 - t) + t) % t := by congr 1; omega
        _ = x + 3 - t := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [heq]; omega

/-- **Claim 2 (`clm:ring_of_triangles_opt`)**: In any `t`-ring of triangles (`t ≥ 4` even), there
exist exactly two MTETs, and each has cardinality `t / 2`. For any cyclic triangle ordering `T`
with shared consecutive edges `shared i`, the two MTETs are the even-indexed and odd-indexed
shared edges. -/
theorem triangleRing_mtets_explicit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht4 : 4 ≤ t) (hteven : Even t)
    (T : Fin t ≃ {c : Finset V // c ∈ G.cliqueFinset 3})
    (shared : Fin t → Sym2 V)
    (hshared_edge : ∀ i : Fin t, shared i ∈ G.edgeSet)
    (hshared_cov₁ : ∀ i : Fin t, EdgeCoversTriangle (shared i) (T i).1)
    (hshared_cov₂ : ∀ i : Fin t,
      EdgeCoversTriangle (shared i) (T ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩).1)
    (hdisj_nonadj : ∀ i j : Fin t, i ≠ j →
      (i.val + 1) % t ≠ j.val → (j.val + 1) % t ≠ i.val →
      ∀ e : Sym2 V, e ∈ G.edgeSet →
        ¬ (EdgeCoversTriangle e (T i).1 ∧ EdgeCoversTriangle e (T j).1)) :
    let m := t / 2
    let Se : Finset (Sym2 V) := Finset.univ.image fun k : Fin m => shared ⟨2 * k.val, by omega⟩
    let So : Finset (Sym2 V) := Finset.univ.image fun k : Fin m => shared ⟨2 * k.val + 1, by omega⟩
    Se ≠ So ∧ Se.card = t / 2 ∧ So.card = t / 2 ∧ mtetNum G = t / 2 ∧
    (∀ S : Finset (Sym2 V), IsMinTriangleEdgeTransversal G S ↔ S = Se ∨ S = So) := by
  classical
  have ht_eq : 2 * (t / 2) = t := by rcases hteven with ⟨k, rfl⟩; omega
  have hcard_tri : (G.cliqueFinset 3).card = t := by
    have h1 := Fintype.card_congr T
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  -- Helper: if (i+1)%t = j, then i and (j+1)%t are distinct and non-consecutive
  have hstep2_nonadj : ∀ i j : Fin t, (i.val + 1) % t = j.val →
      let j' : Fin t := ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩
      i ≠ j' ∧ (i.val + 1) % t ≠ j'.val ∧ (j'.val + 1) % t ≠ i.val := by
    intro i j h1 j'
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hv : i.val = (j.val + 1) % t := congrArg Fin.val heq
      have h2 : (i.val + 2) % t = i.val := by
        calc (i.val + 2) % t = ((i.val + 1) % t + 1) % t := by rw [Nat.mod_add_mod]
          _ = (j.val + 1) % t := by rw [h1]
          _ = i.val := hv.symm
      exact mod_add_two_ne_self ht4 i.isLt h2
    · rw [h1]; exact Ne.symm (mod_succ_ne_self ht4 j.isLt)
    · intro heq
      have h3 : (i.val + 3) % t = i.val := by
        calc (i.val + 3) % t = (((i.val + 1) % t + 1) % t + 1) % t := by
              rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
          _ = ((j.val + 1) % t + 1) % t := by rw [h1]
          _ = i.val := heq
      exact mod_add_three_ne_self ht4 i.isLt h3
  -- Step 1: shared edges are pairwise distinct
  have hshared_inj : Function.Injective shared := by
    intro i j hij
    by_contra hne
    by_cases h1 : (i.val + 1) % t = j.val
    · obtain ⟨hij', hna1, hna2⟩ := hstep2_nonadj i j h1
      exact hdisj_nonadj i ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩ hij' hna1 hna2
        (shared i) (hshared_edge i) ⟨hshared_cov₁ i, hij ▸ hshared_cov₂ j⟩
    · by_cases h2 : (j.val + 1) % t = i.val
      · obtain ⟨hji', hna1, hna2⟩ := hstep2_nonadj j i h2
        exact hdisj_nonadj j ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ hji' hna1 hna2
          (shared j) (hshared_edge j) ⟨hshared_cov₁ j, hij.symm ▸ hshared_cov₂ i⟩
      · exact hdisj_nonadj i j hne h1 h2 (shared i) (hshared_edge i)
          ⟨hshared_cov₁ i, hij ▸ hshared_cov₁ j⟩
  -- Step 2: Every edge covers at most 2 triangles, and if 2 then it equals shared i
  have hedge_cov : ∀ e ∈ G.edgeSet,
      ((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card ≤ 2 ∧
      (((G.cliqueFinset 3).filter (EdgeCoversTriangle e)).card = 2 →
        ∃ i : Fin t, e = shared i) := by
    intro e he
    let cov := (G.cliqueFinset 3).filter (EdgeCoversTriangle e)
    have hle2 : cov.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
      have ht₁ := (Finset.mem_filter.mp hc₁).1
      have ht₂ := (Finset.mem_filter.mp hc₂).1
      have ht₃ := (Finset.mem_filter.mp hc₃).1
      let a := T.symm ⟨c₁, ht₁⟩
      let b := T.symm ⟨c₂, ht₂⟩
      let c := T.symm ⟨c₃, ht₃⟩
      have hab : a ≠ b := fun h => h12 (congrArg Subtype.val (T.symm.injective h))
      have hac : a ≠ c := fun h => h13 (congrArg Subtype.val (T.symm.injective h))
      have hbc : b ≠ c := fun h => h23 (congrArg Subtype.val (T.symm.injective h))
      have hTa : (T a).1 = c₁ := congrArg Subtype.val (T.apply_symm_apply ⟨c₁, ht₁⟩)
      have hTb : (T b).1 = c₂ := congrArg Subtype.val (T.apply_symm_apply ⟨c₂, ht₂⟩)
      have hTc : (T c).1 = c₃ := congrArg Subtype.val (T.apply_symm_apply ⟨c₃, ht₃⟩)
      rcases fin_three_nonconsec ht4 a b c hab hac hbc with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact hdisj_nonadj a b hab p1 p2 e he
          ⟨hTa.symm ▸ (Finset.mem_filter.mp hc₁).2, hTb.symm ▸ (Finset.mem_filter.mp hc₂).2⟩
      · exact hdisj_nonadj a c hac p1 p2 e he
          ⟨hTa.symm ▸ (Finset.mem_filter.mp hc₁).2, hTc.symm ▸ (Finset.mem_filter.mp hc₃).2⟩
      · exact hdisj_nonadj b c hbc p1 p2 e he
          ⟨hTb.symm ▸ (Finset.mem_filter.mp hc₂).2, hTc.symm ▸ (Finset.mem_filter.mp hc₃).2⟩
    refine ⟨hle2, fun h2 => ?_⟩
    obtain ⟨c₁, c₂, h12, hpair⟩ := Finset.card_eq_two.mp h2
    have hc₁ : c₁ ∈ cov := by dsimp only [cov]; rw [hpair]; simp
    have hc₂ : c₂ ∈ cov := by dsimp only [cov]; rw [hpair]; simp
    have ht₁ := (Finset.mem_filter.mp hc₁).1
    have ht₂ := (Finset.mem_filter.mp hc₂).1
    let a := T.symm ⟨c₁, ht₁⟩
    let b := T.symm ⟨c₂, ht₂⟩
    have hab : a ≠ b := fun h => h12 (congrArg Subtype.val (T.symm.injective h))
    have hTa : (T a).1 = c₁ := congrArg Subtype.val (T.apply_symm_apply ⟨c₁, ht₁⟩)
    have hTb : (T b).1 = c₂ := congrArg Subtype.val (T.apply_symm_apply ⟨c₂, ht₂⟩)
    have hconsec : (a.val + 1) % t = b.val ∨ (b.val + 1) % t = a.val := by
      by_contra hno; push Not at hno
      exact hdisj_nonadj a b hab hno.1 hno.2 e he
        ⟨hTa.symm ▸ (Finset.mem_filter.mp hc₁).2, hTb.symm ▸ (Finset.mem_filter.mp hc₂).2⟩
    rcases hconsec with hab' | hba'
    · refine ⟨a, ?_⟩
      have hb_eq : (⟨(a.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = b := Fin.ext hab'
      have hsc2' : EdgeCoversTriangle (shared a) (T b).1 := by
        have := hshared_cov₂ a; rw [hb_eq] at this; exact this
      exact edge_eq_of_covers_two_distinct_triangles
        (SimpleGraph.mem_cliqueFinset_iff.mp (T a).2)
        (SimpleGraph.mem_cliqueFinset_iff.mp (T b).2)
        (fun h => h12 (hTa.symm.trans (h.trans hTb)))
        he (hshared_edge a)
        (hTa.symm ▸ (Finset.mem_filter.mp hc₁).2)
        (hTb.symm ▸ (Finset.mem_filter.mp hc₂).2)
        (hshared_cov₁ a) hsc2'
    · refine ⟨b, ?_⟩
      have ha_eq : (⟨(b.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = a := Fin.ext hba'
      have hsc2' : EdgeCoversTriangle (shared b) (T a).1 := by
        have := hshared_cov₂ b; rw [ha_eq] at this; exact this
      exact edge_eq_of_covers_two_distinct_triangles
        (SimpleGraph.mem_cliqueFinset_iff.mp (T b).2)
        (SimpleGraph.mem_cliqueFinset_iff.mp (T a).2)
        (fun h => h12 (hTa.symm.trans (h.symm.trans hTb)))
        he (hshared_edge b)
        (hTb.symm ▸ (Finset.mem_filter.mp hc₂).2)
        (hTa.symm ▸ (Finset.mem_filter.mp hc₁).2)
        (hshared_cov₁ b) hsc2'
  -- Step 3: Even and odd sets Se and So
  let m := t / 2
  let Se : Finset (Sym2 V) := Finset.univ.image fun k : Fin m => shared ⟨2 * k.val, by omega⟩
  let So : Finset (Sym2 V) := Finset.univ.image fun k : Fin m => shared ⟨2 * k.val + 1, by omega⟩
  have hSe_card : Se.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro k₁ k₂ h
      have hv : 2 * k₁.val = 2 * k₂.val := congrArg Fin.val (hshared_inj h)
      exact Fin.ext (by omega)
  have hSo_card : So.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro k₁ k₂ h
      have hv : 2 * k₁.val + 1 = 2 * k₂.val + 1 := congrArg Fin.val (hshared_inj h)
      exact Fin.ext (by omega)
  have hSe_ne_So : Se ≠ So := by
    intro h
    have h0 : shared ⟨0, by omega⟩ ∈ So := by
      rw [← h]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp h0 with ⟨k, _, hk⟩
    have hv : 2 * k.val + 1 = 0 := congrArg Fin.val (hshared_inj hk)
    omega
  have hSe_tet : IsTriangleEdgeTransversal G Se := by
    rw [isTriangleEdgeTransversal_iff_finset]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact G.mem_edgeFinset.mpr (hshared_edge _)
    · intro c hc
      let i := T.symm ⟨c, hc⟩
      have hTi : (T i).1 = c := congrArg Subtype.val (T.apply_symm_apply ⟨c, hc⟩)
      by_cases hev : i.val % 2 = 0
      · let k : Fin m := ⟨i.val / 2, by omega⟩
        have hi_eq : (⟨2 * k.val, by omega⟩ : Fin t) = i := Fin.ext (by dsimp [k]; omega)
        have hT_eq : (T ⟨2 * k.val, by omega⟩).1 = c := by rw [hi_eq, hTi]
        have hcov : EdgeCoversTriangle (shared ⟨2 * k.val, by omega⟩) c :=
          Eq.mp (congrArg (EdgeCoversTriangle (shared ⟨2 * k.val, by omega⟩)) hT_eq)
            (hshared_cov₁ ⟨2 * k.val, by omega⟩)
        exact ⟨shared ⟨2 * k.val, by omega⟩,
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hcov⟩
      · let k : Fin m := ⟨(i.val - 1) / 2, by omega⟩
        have hi_eq : (⟨(2 * k.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i := by
          apply Fin.ext
          dsimp only
          have hlt : 2 * k.val + 1 < t := by dsimp [k]; omega
          rw [Nat.mod_eq_of_lt hlt]
          dsimp [k]; omega
        have hcov : EdgeCoversTriangle (shared ⟨2 * k.val, by omega⟩) c := by
          have h1 := hshared_cov₂ ⟨2 * k.val, by omega⟩
          rwa [hi_eq, hTi] at h1
        exact ⟨shared ⟨2 * k.val, by omega⟩,
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hcov⟩
  have hSo_tet : IsTriangleEdgeTransversal G So := by
    rw [isTriangleEdgeTransversal_iff_finset]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact G.mem_edgeFinset.mpr (hshared_edge _)
    · intro c hc
      let i := T.symm ⟨c, hc⟩
      have hTi : (T i).1 = c := congrArg Subtype.val (T.apply_symm_apply ⟨c, hc⟩)
      by_cases hodd : i.val % 2 = 1
      · let k : Fin m := ⟨i.val / 2, by omega⟩
        have hi_eq : (⟨2 * k.val + 1, by omega⟩ : Fin t) = i := Fin.ext (by dsimp [k]; omega)
        have hT_eq : (T ⟨2 * k.val + 1, by omega⟩).1 = c := by rw [hi_eq, hTi]
        have hcov : EdgeCoversTriangle (shared ⟨2 * k.val + 1, by omega⟩) c :=
          Eq.mp (congrArg (EdgeCoversTriangle (shared ⟨2 * k.val + 1, by omega⟩)) hT_eq)
            (hshared_cov₁ ⟨2 * k.val + 1, by omega⟩)
        exact ⟨shared ⟨2 * k.val + 1, by omega⟩,
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hcov⟩
      · by_cases hi0 : i.val = 0
        · let k : Fin m := ⟨m - 1, by omega⟩
          have hi_eq : (⟨(2 * k.val + 1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i := by
            apply Fin.ext
            dsimp only
            have hsum : 2 * k.val + 1 + 1 = t := by dsimp [k]; omega
            rw [hsum, Nat.mod_self, hi0]
          have hcov : EdgeCoversTriangle (shared ⟨2 * k.val + 1, by omega⟩) c := by
            have h1 := hshared_cov₂ ⟨2 * k.val + 1, by omega⟩
            rwa [hi_eq, hTi] at h1
          exact ⟨shared ⟨2 * k.val + 1, by omega⟩,
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hcov⟩
        · let k : Fin m := ⟨(i.val - 2) / 2, by omega⟩
          have hi_eq : (⟨(2 * k.val + 1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i := by
            apply Fin.ext
            dsimp only
            have hlt : 2 * k.val + 1 + 1 < t := by dsimp [k]; omega
            rw [Nat.mod_eq_of_lt hlt]
            dsimp [k]; omega
          have hcov : EdgeCoversTriangle (shared ⟨2 * k.val + 1, by omega⟩) c := by
            have h1 := hshared_cov₂ ⟨2 * k.val + 1, by omega⟩
            rwa [hi_eq, hTi] at h1
          exact ⟨shared ⟨2 * k.val + 1, by omega⟩,
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hcov⟩
  have hlb : ∀ S, IsTriangleEdgeTransversal G S → m ≤ S.card := by
    intro S hS
    have hle := card_cliqueFinset_le_mul_of_tet hS fun e heS =>
      (hedge_cov e (hS.subset_edgeSet e heS)).1
    rw [hcard_tri] at hle
    omega
  have hmtet : mtetNum G = m := by
    apply le_antisymm
    · exact hSe_card ▸ mtetNum_le_card hSe_tet
    · obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal G
      calc m ≤ S.card := hlb S hS.isTET
        _ = mtetNum G := hcard
  refine ⟨hSe_ne_So, hSe_card, hSo_card, hmtet, fun S => ?_⟩
  rw [isMinTriangleEdgeTransversal_iff_card_eq, hmtet]
  constructor
  · rintro ⟨hS, hcard⟩
    have h2m : (G.cliqueFinset 3).card = 2 * S.card := by rw [hcard_tri, hcard]; omega
    obtain ⟨heach, hdisj⟩ := tet_double_count_eq hS
      (fun e heS => (hedge_cov e (hS.subset_edgeSet e heS)).1) h2m
    have hshared_only : ∀ e ∈ S, ∃ j : Fin t, e = shared j :=
      fun e heS => (hedge_cov e (hS.subset_edgeSet e heS)).2 (heach e heS)
    have hcov_T : ∀ i : Fin t,
        shared i ∈ S ∨ shared ⟨(i.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      intro i
      obtain ⟨e, heS, hecov⟩ := (isTriangleEdgeTransversal_iff_finset.mp hS).2 (T i).1 (T i).2
      obtain ⟨j, rfl⟩ := hshared_only e heS
      by_cases hji : j = i
      · exact Or.inl (hji ▸ heS)
      · by_cases hnext : (j.val + 1) % t = i.val
        · have hj_eq : j = ⟨(i.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            dsimp only
            have hi := i.isLt; have hj := j.isLt
            by_cases hlt : j.val + 1 < t
            · rw [Nat.mod_eq_of_lt hlt] at hnext
              have hsplit : i.val + t - 1 = j.val + t := by omega
              rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · have hj' : j.val + 1 = t := by omega
              rw [hj', Nat.mod_self] at hnext
              have hsplit : i.val + t - 1 = t - 1 := by omega
              rw [hsplit, Nat.mod_eq_of_lt (by omega)]; omega
          exact Or.inr (hj_eq ▸ heS)
        · exfalso
          by_cases hprev : (i.val + 1) % t = j.val
          · obtain ⟨hij', hna1, hna2⟩ := hstep2_nonadj i j hprev
            exact hdisj_nonadj i ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩ hij' hna1 hna2
              (shared j) (hshared_edge j) ⟨hecov, hshared_cov₂ j⟩
          · exact hdisj_nonadj i j (Ne.symm hji) hprev hnext (shared j) (hshared_edge j)
              ⟨hecov, hshared_cov₁ j⟩
    have hno_adj : ∀ i : Fin t, shared i ∈ S →
        shared ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ∉ S := by
      intro i hiS hnextS
      let i' : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
      have hne_i : i ≠ i' := fun h =>
        mod_succ_ne_self ht4 i.isLt (congrArg Fin.val h).symm
      exact hdisj (shared i) hiS (shared i') hnextS (fun h => hne_i (hshared_inj h))
        (T i').1 (T i').2 ⟨hshared_cov₂ i, hshared_cov₁ i'⟩
    rcases hcov_T ⟨0, by omega⟩ with h0 | hlast
    · left
      have hall : ∀ k (hk : k < m), shared ⟨2 * k, by omega⟩ ∈ S := by
        intro k
        induction k with
        | zero => intro _; exact h0
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hnot : shared ⟨2 * k + 1, by omega⟩ ∉ S := by
            have h1 := hno_adj ⟨2 * k, by omega⟩ hprev
            have heq : (⟨(2 * k + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
                ⟨2 * k + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq] at h1
            exact h1
          rcases hcov_T ⟨2 * k + 2, by omega⟩ with h2 | h1
          · exact h2
          · exfalso
            have heq : (⟨(2 * k + 2 + t - 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
                ⟨2 * k + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              have hsplit : 2 * k + 2 + t - 1 = (2 * k + 1) + t := by omega
              rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [heq] at h1
            exact hnot h1
      have hsub : Se ⊆ S := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact hall k.val k.isLt
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hSe_card])).symm
    · right
      have htm1 : shared ⟨t - 1, by omega⟩ ∈ S := by
        have heq : (⟨(0 + t - 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
            ⟨t - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [heq] at hlast
        exact hlast
      have hnot0 : shared ⟨0, by omega⟩ ∉ S := by
        have h1 := hno_adj ⟨t - 1, by omega⟩ htm1
        have heq : (⟨((t - 1) + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
            ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have hsplit : t - 1 + 1 = t := by omega
          rw [hsplit, Nat.mod_self]
        rw [heq] at h1
        exact h1
      have hall : ∀ k (hk : k < m), shared ⟨2 * k + 1, by omega⟩ ∈ S := by
        intro k
        induction k with
        | zero =>
          intro hk
          rcases hcov_T ⟨1, by omega⟩ with h1 | h0'
          · exact h1
          · exfalso
            have heq : (⟨(1 + t - 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
                ⟨0, by omega⟩ := by
              apply Fin.ext
              dsimp only
              have hsplit : 1 + t - 1 = t := by omega
              rw [hsplit, Nat.mod_self]
            rw [heq] at h0'
            exact hnot0 h0'
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hnot : shared ⟨2 * k + 2, by omega⟩ ∉ S := by
            have h1 := hno_adj ⟨2 * k + 1, by omega⟩ hprev
            have heq : (⟨(2 * k + 1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
                ⟨2 * k + 2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq] at h1
            exact h1
          rcases hcov_T ⟨2 * k + 3, by omega⟩ with h3 | h2
          · exact h3
          · exfalso
            have heq : (⟨(2 * k + 3 + t - 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) =
                ⟨2 * k + 2, by omega⟩ := by
              apply Fin.ext
              dsimp only
              have hsplit : 2 * k + 3 + t - 1 = (2 * k + 2) + t := by omega
              rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [heq] at h2
            exact hnot h2
      have hsub : So ⊆ S := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact hall k.val k.isLt
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hSo_card])).symm
  · rintro (rfl | rfl)
    · exact ⟨hSe_tet, hSe_card⟩
    · exact ⟨hSo_tet, hSo_card⟩

/-- **Claim 2 (`clm:ring_of_triangles_opt`)** stated directly in terms of `IsTriangleRing G t`:
every `t`-ring of triangles (`t ≥ 4` even) has exactly two MTETs, and each has cardinality `t / 2`.
-/
theorem triangleRing_exactly_two_mtets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hring : IsTriangleRing G t) :
    (∃ S₁ S₂ : Finset (Sym2 V), S₁ ≠ S₂ ∧ S₁.card = t / 2 ∧ S₂.card = t / 2 ∧
      ∀ S : Finset (Sym2 V), IsMinTriangleEdgeTransversal G S ↔ S = S₁ ∨ S = S₂) ∧
    mtetNum G = t / 2 := by
  obtain ⟨ht4, hraw⟩ := isTriangleRing_iff.mp hring
  obtain ⟨hteven, _, T, hshared, hdisj⟩ := isTriangleRingRaw_iff.mp hraw
  choose shared hse hsc1 hsc2 using hshared
  have hmain := triangleRing_mtets_explicit ht4 hteven T shared hse hsc1 hsc2 hdisj
  obtain ⟨hne, hc1, hc2, hmtet, hiff⟩ := hmain
  exact ⟨⟨_, _, hne, hc1, hc2, hiff⟩, hmtet⟩

end TriangleRing

/-! ### Claims 6 and 7: Subgraph and edge-disjoint decomposition lower bounds -/

section SubgraphLowerBounds

variable {V : Type*} [DecidableEq V]

/-- Build the spanning subgraph `H = (V, E')` of `G` with edge set `E' ⊆ G.edgeFinset`. -/
@[expose] def edgeSubgraph (G : SimpleGraph V) (E' : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ E'
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

instance instDecidableAdjEdgeSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (E' : Finset (Sym2 V)) : DecidableRel (edgeSubgraph G E').Adj := fun _ _ => by
  dsimp [edgeSubgraph]; infer_instance

/-- **Claim 6 (`clm:sub_optimal_parts`)**: For any edge subset `E' ⊆ G.edgeFinset` and its
spanning subgraph `H = edgeSubgraph G E'`, every triangle edge transversal `S` of `G` contains at
least `mtetNum H` edges of `E'`. -/
theorem mtetNum_le_card_inter_of_subgraph {G : SimpleGraph V} {E' S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal G S) :
    mtetNum (edgeSubgraph G E') ≤ (S ∩ E').card := by
  apply mtetNum_le_card
  rw [isTriangleEdgeTransversal_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_inter.mp he with ⟨heS, heE'⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨hS.subset_edgeSet s(u, v) heS, heE'⟩
  · intro t ht
    have htG : G.IsNClique 3 t := ⟨fun a ha b hb hab => (ht.1 ha hb hab).1, ht.2⟩
    obtain ⟨e, heS, hecov⟩ := hS.covers htG
    refine ⟨e, Finset.mem_inter.mpr ⟨heS, ?_⟩, hecov⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (hS.subset_edgeSet s(u, v) heS)
      have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp hecov
      exact (ht.1 hu hv huv).2

/-- **Claim 7 (`clm:tria_edge_lower_bound`)**: If `E₁, ..., E_m` are pairwise disjoint subsets of
edges of `G` with spanning subgraphs `H_i = edgeSubgraph G (E_i)`, then every triangle edge
transversal `S` of `G` contains at least `mtetNum (H_i)` edges of each `E_i`, and therefore
`∑ i, mtetNum (H_i) ≤ S.card`. -/
theorem sum_mtetNum_le_card_of_disjoint_subgraphs {ι : Type*}
    {G : SimpleGraph V} (I : Finset ι) (E : ι → Finset (Sym2 V))
    (hdisj : Set.PairwiseDisjoint (I : Set ι) E)
    {S : Finset (Sym2 V)} (hS : IsTriangleEdgeTransversal G S) :
    (∀ i ∈ I, mtetNum (edgeSubgraph G (E i)) ≤ (S ∩ E i).card) ∧
    ∑ i ∈ I, mtetNum (edgeSubgraph G (E i)) ≤ S.card := by
  classical
  have hpart : ∀ i ∈ I, mtetNum (edgeSubgraph G (E i)) ≤ (S ∩ E i).card :=
    fun i _ => mtetNum_le_card_inter_of_subgraph hS
  refine ⟨hpart, ?_⟩
  have hdisj' : Set.PairwiseDisjoint (I : Set ι) (fun i => S ∩ E i) :=
    fun i hi j hj hij => (hdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  calc ∑ i ∈ I, mtetNum (edgeSubgraph G (E i))
      ≤ ∑ i ∈ I, (S ∩ E i).card := Finset.sum_le_sum hpart
    _ = (I.biUnion fun i => S ∩ E i).card := (Finset.card_biUnion hdisj').symm
    _ ≤ S.card := Finset.card_le_card fun e he => by
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
        exact (Finset.mem_inter.mp hi).1

end SubgraphLowerBounds

end Papers.arxiv_2402_13985
