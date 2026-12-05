module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03472.Deterministic

/-!
# Boundary Conditions and Set-Dual Sharpness Examples (`arXiv:2404.03472v1`)

This module records two minimal finite examples illustrating why the boundary hypotheses in
`Papers/arxiv_2404_03472/DeterministicSchemes.lean` and
`Papers/arxiv_2404_03472/Deterministic.lean` are needed when formalizing the set-valued dual
results of Section 1 and Section 3 of Lukas Michel and Alex Scott, *Lower bounds for graph
reconstruction with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`) under standard Lean axioms:

1. **Vertex-count threshold `3 ≤ n` in `\label{lem:detnonadboundscoverfree}` (`main.tex`
   L233–235, L386–394)**:
   The lower bound $t(|\mathcal{Q}^*|, 2, 2\Delta - 2) = t(n, 2, 2\Delta - 2)$ uses
   $|\mathcal{Q}^*| = n$, i.e., injectivity of the vertex slices `v ↦ 𝒬.memSlice v`. When
   $n = 2$ (`V = Fin 2`), `{Finset.univ}` is already a `1`-query scheme for every `Δ`, giving
   `minMisQueries (Fin 2) Δ = 1` for every `1 ≤ Δ`, whereas
   `Finset.coverFreeLength 2 2 (2 * Δ - 2) = 2`
   (`counterexample_lem_detnonadboundscoverfree_fin_two`,
   `counterexample_lem_detnonadboundscoverfree_fin_two_one`). On `Fin 2` the two vertex slices
   coincide (`𝒬.memSlice 0 = 𝒬.memSlice 1`), showing that `3 ≤ Fintype.card V` is sharp in
   `IsMisQueryScheme.memSlice_injective` and `coverFreeLength_le_minMisQueries`.
2. **Slice injectivity in `\label{lem:coverfreereconstrat}` (`main.tex` L380–384)**:
   When the dual $\mathcal{Q}^* = \{\mathcal{Q}_v : v \in V\}$ is represented as a set family
   (`queryDual 𝒬`), identical vertex slices merge in `queryDual 𝒬` (as opposed to an indexed
   tuple $(\mathcal{Q}_v)_{v \in V}$). On `V = Fin 3` with `Δ = 1`, the query family
   `𝒬 = {{0, 1, 2}, {0, 1}}` has `(queryDual 𝒬).card = 2` since `𝒬.memSlice 0 = 𝒬.memSlice 1`, so
   `(queryDual 𝒬).IsGenCoverFree 2 (2 * 1)` holds vacuously while `𝒬` does not distinguish
   `fromEdgeSet {s(0, 2)}` from `fromEdgeSet {s(1, 2)}`
   (`counterexample_lem_coverfreereconstrat_fin_three`). Adding injectivity of `v ↦ 𝒬.memSlice v`
   in `isMisQueryScheme_of_isGenCoverFree_queryDual` makes this implicit distinctness explicit.

## Main declarations

- `isMisQueryScheme_univ_fin_two`, `not_injective_memSlice_univ_fin_two`,
  `minMisQueries_fin_two_eq_one`, `counterexample_lem_detnonadboundscoverfree_fin_two`,
  `counterexample_lem_detnonadboundscoverfree_fin_two_one`.
- `counterexample_lem_coverfreereconstrat_fin_three`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 & Section 3 (`\label{lem:detnonadboundscoverfree}`, L233–235, L386–394):
  `counterexample_lem_detnonadboundscoverfree_fin_two`,
  `counterexample_lem_detnonadboundscoverfree_fin_two_one`.
- Section 3 (`\label{lem:coverfreereconstrat}`, L380–384):
  `counterexample_lem_coverfreereconstrat_fin_three`.

## Formalization Notes

See `Main declarations` above.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

private lemma singleEdge_ncard_le_one {V : Type*} {u w : V} (x : V) :
    ((SimpleGraph.fromEdgeSet {s(u, w)}).neighborSet x).ncard ≤ 1 := by
  classical
  by_cases hxu : x = u
  · subst hxu
    have hsub : (SimpleGraph.fromEdgeSet {s(x, w)}).neighborSet x ⊆ {w} := by
      intro y hy
      rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
      rcases hy.1 with ⟨_, rfl⟩ | ⟨_, heq⟩
      · rfl
      · exact (hy.2 heq.symm).elim
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans (by simp)
  · by_cases hxw : x = w
    · subst hxw
      have hsub : (SimpleGraph.fromEdgeSet {s(u, x)}).neighborSet x ⊆ {u} := by
        intro y hy
        rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
        rcases hy.1 with ⟨_, heq⟩ | ⟨_, rfl⟩
        · exact (hy.2 heq.symm).elim
        · rfl
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans (by simp)
    · have hsub : (SimpleGraph.fromEdgeSet {s(u, w)}).neighborSet x ⊆ ∅ := by
        intro y hy
        rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
        rcases hy.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hxu rfl).elim
        · exact (hxw rfl).elim
      exact (Set.ncard_le_ncard hsub Set.finite_empty).trans (by simp)

/-! ### 1. Sharpness of `3 ≤ n` on `Fin 2` -/

section FinTwoCounterexample

/-- On `Fin 2`, `{Finset.univ}` is a `1`-query scheme for every degree bound `Δ`. -/
theorem isMisQueryScheme_univ_fin_two (Δ : ℕ) :
    IsMisQueryScheme Δ ({Finset.univ} : Finset (Finset (Fin 2))) := by
  rw [isMisQueryScheme_def]
  intro G H _ _ hne
  refine ⟨Finset.univ, Finset.mem_singleton_self _, fun I ⟨hIG, hIH⟩ ↦ ?_⟩
  rw [isMaximalIndepOn_finset_iff] at hIG hIH
  have hdiff : ¬ (G.Adj 0 1 ↔ H.Adj 0 1) := by
    intro hiff
    apply hne
    ext u v
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
    · simp
    · exact hiff
    · simp [adj_comm, hiff]
    · simp
  by_cases hG : G.Adj 0 1
  · have hH : ¬ H.Adj 0 1 := fun h ↦ hdiff (iff_of_true hG h)
    have h0I : (0 : Fin 2) ∈ I := by
      by_contra h0
      obtain ⟨u, _, hu⟩ := hIH.2.2 0 (Finset.mem_univ _) h0
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · exact hu.ne rfl
      · exact hH hu.symm
    have h1I : (1 : Fin 2) ∈ I := by
      by_contra h1
      obtain ⟨u, _, hu⟩ := hIH.2.2 1 (Finset.mem_univ _) h1
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · exact hH hu
      · exact hu.ne rfl
    exact hIG.2.1 h0I h1I (by decide) hG
  · have hH : H.Adj 0 1 := by
      by_contra hHn
      exact hdiff (iff_of_false hG hHn)
    have h0I : (0 : Fin 2) ∈ I := by
      by_contra h0
      obtain ⟨u, _, hu⟩ := hIG.2.2 0 (Finset.mem_univ _) h0
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · exact hu.ne rfl
      · exact hG hu.symm
    have h1I : (1 : Fin 2) ∈ I := by
      by_contra h1
      obtain ⟨u, _, hu⟩ := hIG.2.2 1 (Finset.mem_univ _) h1
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · exact hG hu
      · exact hu.ne rfl
    exact hIH.2.1 h0I h1I (by decide) hH

/-- The `1`-query scheme `{Finset.univ}` on `Fin 2` has colliding dual slices at `0` and `1`. -/
theorem not_injective_memSlice_univ_fin_two :
    ¬ Function.Injective
      (fun v : Fin 2 ↦ ({Finset.univ} : Finset (Finset (Fin 2))).memSlice v) := by
  intro hinj
  have heq : (0 : Fin 2) = 1 := hinj (by
    ext Q
    simp only [Finset.mem_memSlice, Finset.mem_singleton]
    constructor <;> rintro ⟨rfl, _⟩ <;> exact ⟨rfl, Finset.mem_univ _⟩)
  exact absurd heq (by decide)

/-- Exact query complexity on `Fin 2`: `minMisQueries (Fin 2) Δ = 1` for every `1 ≤ Δ`. -/
theorem minMisQueries_fin_two_eq_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    minMisQueries (Fin 2) Δ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (minMisQueries_le (isMisQueryScheme_univ_fin_two Δ)).trans_eq (Finset.card_singleton _)
  · by_contra hlt
    have hzero : minMisQueries (Fin 2) Δ = 0 := by omega
    obtain ⟨𝒬, hcard, h𝒬⟩ := minMisQueries_spec (Fin 2) Δ
    rw [isMisQueryScheme_def] at h𝒬
    rw [hzero, Finset.card_eq_zero] at hcard
    have hbot : ∀ v : Fin 2, ((⊥ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ Δ := fun v ↦ by
      simp
    have htop : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ Δ := by
      have h1 : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard ≤ 1 := by
        rw [forall_ncard_neighborSet_le_iff_maxDegree_le]
        simp
      exact fun v ↦ (h1 v).trans hΔ
    have hne : (⊥ : SimpleGraph (Fin 2)) ≠ (⊤ : SimpleGraph (Fin 2)) := by
      intro heq
      have htop_adj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
      rw [← heq] at htop_adj
      simp at htop_adj
    obtain ⟨Q, hQ, _⟩ := h𝒬 hbot htop hne
    rw [hcard] at hQ
    exact Finset.notMem_empty Q hQ

/-- On `Fin 2`, for every `1 ≤ Δ`, `minMisQueries (Fin 2) Δ = 1` whereas
`2 ≤ Finset.coverFreeLength (Fintype.card (Fin 2)) 2 (2 * Δ - 2)`, demonstrating sharpness of the
`3 ≤ Fintype.card V` condition in `coverFreeLength_le_minMisQueries`. -/
theorem counterexample_lem_detnonadboundscoverfree_fin_two {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    minMisQueries (Fin 2) Δ = 1 ∧
      2 ≤ Finset.coverFreeLength (Fintype.card (Fin 2)) 2 (2 * Δ - 2) := by
  refine ⟨minMisQueries_fin_two_eq_one hΔ, ?_⟩
  rw [Fintype.card_fin, PaperLib.Finset.coverFreeLength_two_two]

/-- Strict inequality at `V = Fin 2, Δ = 1`:
`minMisQueries (Fin 2) 1 < Finset.coverFreeLength (Fintype.card (Fin 2)) 2 (2 * 1 - 2)`. -/
theorem counterexample_lem_detnonadboundscoverfree_fin_two_one :
    minMisQueries (Fin 2) 1 < Finset.coverFreeLength (Fintype.card (Fin 2)) 2 (2 * 1 - 2) := by
  have h := counterexample_lem_detnonadboundscoverfree_fin_two (Δ := 1) le_rfl
  omega

end FinTwoCounterexample

/-! ### 2. Sharpness of Slice Injectivity for Set-Valued Duals on `Fin 3` -/

section FinThreeCounterexample

/-- On `V = Fin 3` with `Δ = 1`, the query family `𝒬 = {{0, 1, 2}, {0, 1}}` satisfies
`(queryDual 𝒬).IsGenCoverFree 2 (2 * 1)` because `𝒬.memSlice 0 = 𝒬.memSlice 1` collapses
`(queryDual 𝒬).card = 2`, yet `𝒬` does not separate `SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}`
from `SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}`. -/
theorem counterexample_lem_coverfreereconstrat_fin_three :
    let 𝒬 : Finset (Finset (Fin 3)) := {({0, 1, 2} : Finset (Fin 3)), {0, 1}}
    (queryDual 𝒬).IsGenCoverFree 2 (2 * 1) ∧ ¬ IsMisQueryScheme 1 𝒬 := by
  intro 𝒬
  let Q₀ : Finset (Fin 3) := {0, 1, 2}
  let Q₁ : Finset (Fin 3) := {0, 1}
  have h𝒬_eq : 𝒬 = {Q₀, Q₁} := rfl
  constructor
  · have hslice01 : 𝒬.memSlice 0 = 𝒬.memSlice 1 := by
      ext Q
      simp only [Finset.mem_memSlice, h𝒬_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro ⟨rfl | rfl, _⟩
      · exact ⟨Or.inl rfl, by simp [Q₀]⟩
      · exact ⟨Or.inr rfl, by simp [Q₁]⟩
      · exact ⟨Or.inl rfl, by simp [Q₀]⟩
      · exact ⟨Or.inr rfl, by simp [Q₁]⟩
    have hdual_sub : queryDual 𝒬 ⊆ {𝒬.memSlice 0, 𝒬.memSlice 2} := by
      intro ℱ hℱ
      obtain ⟨v, rfl⟩ := mem_queryDual.mp hℱ
      rcases v with ⟨_ | _ | _ | k, hk⟩
      · exact Finset.mem_insert_self _ _
      · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, ← hslice01]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · omega
    have hdual_card : (queryDual 𝒬).card ≤ 2 :=
      (Finset.card_le_card hdual_sub).trans Finset.card_le_two
    rw [Finset.isGenCoverFree_def]
    intro 𝒜 h𝒜mem h𝒜card ℬ hℬmem _
    have h𝒜sub : 𝒜 ⊆ queryDual 𝒬 := fun A hA ↦ h𝒜mem A hA
    have h𝒜eq : 𝒜 = queryDual 𝒬 :=
      Finset.eq_of_subset_of_card_le h𝒜sub (hdual_card.trans h𝒜card.symm.le)
    refine ⟨Q₀, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := mem_queryDual.mp (h𝒜mem A hA)
      refine Finset.mem_memSlice.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
      fin_cases v <;> simp [Q₀]
    · exfalso
      exact (hℬmem B hB).2 (h𝒜eq ▸ (hℬmem B hB).1)
  · intro hscheme
    rw [isMisQueryScheme_def] at hscheme
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}
    let H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}
    have hG : ∀ v : Fin 3, (G.neighborSet v).ncard ≤ 1 := fun v ↦ singleEdge_ncard_le_one v
    have hH : ∀ v : Fin 3, (H.neighborSet v).ncard ≤ 1 := fun v ↦ singleEdge_ncard_le_one v
    have hGH : G ≠ H := by
      intro heq
      have hG02 : G.Adj 0 2 := by
        rw [fromEdgeSet_adj, Set.mem_singleton_iff]
        exact ⟨rfl, by decide⟩
      rw [heq, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hG02
      rcases hG02.1 with ⟨h01, _⟩ | ⟨h02, _⟩ <;> exact absurd (by first | exact h01 | exact h02)
        (by decide)
    obtain ⟨Q, hQ, hsep⟩ := hscheme hG hH hGH
    have hIQ : Q₁ ⊆ Q := by
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · intro x hx
        simp only [Q₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      · rw [Finset.mem_singleton.mp hQ']
    have hGind : G.IsIndepSet (Q₁ : Set (Fin 3)) := by
      intro a ha b hb _ hadj
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      rw [Finset.mem_coe] at ha hb
      simp only [Q₁, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases hadj.1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rcases hb with hb0 | hb1 <;> exact absurd (by first | exact hb0 | exact hb1) (by decide)
      · rcases ha with ha0 | ha1 <;> exact absurd (by first | exact ha0 | exact ha1) (by decide)
    have hHind : H.IsIndepSet (Q₁ : Set (Fin 3)) := by
      intro a ha b hb _ hadj
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      rw [Finset.mem_coe] at ha hb
      simp only [Q₁, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases hadj.1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rcases hb with hb0 | hb1 <;> exact absurd (by first | exact hb0 | exact hb1) (by decide)
      · rcases ha with ha0 | ha1 <;> exact absurd (by first | exact ha0 | exact ha1) (by decide)
    refine hsep Q₁ ⟨?_, ?_⟩
    · refine isMaximalIndepOn_finset_iff.mpr ⟨hIQ, hGind, fun x hxQ hxI ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · have hx2 : x = 2 := by
          simp only [Q₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hxQ hxI
          rcases hxQ with rfl | rfl | rfl
          · exact (hxI.1 rfl).elim
          · exact (hxI.2 rfl).elim
          · rfl
        subst hx2
        refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        rw [fromEdgeSet_adj, Set.mem_singleton_iff]
        exact ⟨rfl, by decide⟩
      · rw [Finset.mem_singleton.mp hQ'] at hxQ
        exact (hxI hxQ).elim
    · refine isMaximalIndepOn_finset_iff.mpr ⟨hIQ, hHind, fun x hxQ hxI ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · have hx2 : x = 2 := by
          simp only [Q₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hxQ hxI
          rcases hxQ with rfl | rfl | rfl
          · exact (hxI.1 rfl).elim
          · exact (hxI.2 rfl).elim
          · rfl
        subst hx2
        refine ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [fromEdgeSet_adj, Set.mem_singleton_iff]
        exact ⟨rfl, by decide⟩
      · rw [Finset.mem_singleton.mp hQ'] at hxQ
        exact (hxI hxQ).elim

end FinThreeCounterexample

end Papers.arxiv_2404_03472
