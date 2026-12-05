module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedPathEmbedding

/-!
# Associated-Graph Decomposition Isomorphism for Unified Paths (Section 7)

Proves surjectivity `pathToSet_surjective` of the embedding `pathToSet P` and establishes the
exact associated-graph isomorphism `assocGraph_unifiedPath_iso` for any unified path
`P : UnifiedPath H`:
`assocGraph H ≃g pathGraph (n + 1) ⊕g graphCopies t (pathGraph 2) ⊕g graphCopies t' (pathGraph 3)`.

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 7 (`\label{sec7}`,
  lines 688--725): proof of Theorem 7.2.

## Formalization Notes

None for surjectivity and the associated-graph isomorphism; see `UnifiedPathSpectrum.lean` for
Section 7 Theorem 7.2 and Corollary 7.2 notes.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_07214

/-! ### 1. Surjectivity and Associated-Graph Decomposition -/

section PathDecomposition

variable {V E : Type*} {H : MultiHypergraph V E}

private lemma fin2_eq_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma fin3_eq_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp

private lemma path_pair_classify (P : UnifiedPath H) [DecidableEq V] (m : Fin P.n)
    {A B : unifiedIndex H} (hdisj_AB : Disjoint A.1 B.1)
    (hun_AB : A.1 ∪ B.1 = H.inc (P.edges m)) :
    ∃ u v, pathToSet P u = A ∧ pathToSet P v = B ∧
      ((∃ j₁ j₂, u = .inl (.inl j₁) ∧ v = .inl (.inl j₂) ∧
          (SimpleGraph.pathGraph (P.n + 1)).Adj j₁ j₂) ∨
       (∃ K b₁ b₂, u = .inl (.inr (K, b₁)) ∧ v = .inl (.inr (K, b₂)) ∧ b₁ ≠ b₂) ∨
       (∃ i T b₁ b₂, u = .inr (⟨i, T⟩, b₁) ∧ v = .inr (⟨i, T⟩, b₂) ∧
          (SimpleGraph.pathGraph 3).Adj b₁ b₂)) := by
  have hn := P.two_le_n
  have hinc := pathInc P m
  have hne : m.castSucc ≠ m.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  have hdisj := P.parts_pairwise_disjoint hne
  let S₁ := P.parts m.castSucc
  let S₂ := P.parts m.succ
  let A₁ := A.1 ∩ S₁
  let A₂ := A.1 ∩ S₂
  have hA_sub : A.1 ⊆ S₁ ∪ S₂ := by rw [← hinc, ← hun_AB]; exact Finset.subset_union_left
  have hA_dec : A.1 = A₁ ∪ A₂ := by
    ext x; simp only [A₁, A₂, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx ↦ (Finset.mem_union.mp (hA_sub hx)).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩)
      fun h2 ↦ Or.inr ⟨hx, h2⟩, fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ h2.1⟩
  have hB_eq : B.1 = (S₁ ∪ S₂) \ A.1 := by
    rw [← hinc, ← hun_AB, Finset.union_sdiff_cancel_left hdisj_AB]
  have hAne := nonempty_of_mem_unifiedIndex A.2
  have hBne := nonempty_of_mem_unifiedIndex B.2
  have hAssub : A.1 ⊂ S₁ ∪ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun h ↦ by
    obtain ⟨x, hx⟩ := hBne
    exact Finset.disjoint_left.mp hdisj_AB (h ▸ (hinc ▸ hun_AB ▸ Finset.subset_union_right hx)) hx⟩
  by_cases hA₁ : A₁.Nonempty <;> by_cases hA₂ : A₂.Nonempty
  · by_cases h1full : A₁ = S₁
    · have hA₂_ne : A₂ ≠ S₂ := fun h2f ↦ hAssub.ne (by rw [hA_dec, h1full, h2f])
      have hT := properNonemptySubsets_sdiff Finset.inter_subset_right hA₂ hA₂_ne
      by_cases hm_last : m.val + 1 = P.n
      · have hm_cast : m.castSucc = ⟨P.n - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hm_succ : m.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext hm_last
        have hT' : S₂ \ A₂ ∈ properNonemptySubsets (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) := by
          rw [← hm_succ]; exact hT
        let T : pathEndNParts P := ⟨S₂ \ A₂, hT'⟩
        refine ⟨.inl (.inr (.inr T, 1)), .inl (.inr (.inr T, 0)), Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inl ⟨.inr T, 1, 0, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_endN_one_val]; dsimp only [T]; rw [← hm_cast, ← hm_succ]
          change S₁ ∪ (S₂ \ (S₂ \ A₂)) = A.1
          rw [Finset.sdiff_sdiff_eq_self Finset.inter_subset_right, ← h1full, ← hA_dec]
        · rw [pathToSet_endN_zero_val]
          change S₂ \ A₂ = B.1
          rw [hB_eq, hA_dec, h1full, disjoint_sdiff_union_compl hdisj le_rfl
            Finset.inter_subset_right, Finset.sdiff_self, Finset.empty_union]
      · let i : Fin (P.n - 1) := ⟨m.val, by omega⟩
        have hm_cast : (⟨i.val, by omega⟩ : Fin (P.n + 1)) = m.castSucc := Fin.ext rfl
        have hm_succ : (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) = m.succ := Fin.ext rfl
        have hT' : S₂ \ A₂ ∈ properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩) := by
          rw [hm_succ]; exact hT
        let T : pathP3Parts P i := ⟨S₂ \ A₂, hT'⟩
        refine ⟨.inr (⟨i, T⟩, 0), .inr (⟨i, T⟩, 1), Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inr ⟨i, T, 0, 1, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_p3_zero_val]; dsimp only [T]; rw [hm_cast, hm_succ]
          change S₁ ∪ (S₂ \ (S₂ \ A₂)) = A.1
          rw [Finset.sdiff_sdiff_eq_self Finset.inter_subset_right, ← h1full, ← hA_dec]
        · rw [pathToSet_p3_one_val]
          change S₂ \ A₂ = B.1
          rw [hB_eq, hA_dec, h1full, disjoint_sdiff_union_compl hdisj le_rfl
            Finset.inter_subset_right, Finset.sdiff_self, Finset.empty_union]
    · by_cases h2full : A₂ = S₂
      · have hT := properNonemptySubsets_sdiff Finset.inter_subset_right hA₁ h1full
        by_cases hm0 : m.val = 0
        · have hm_cast : m.castSucc = 0 := Fin.ext hm0
          have hm_succ : m.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hm0])
          have hT' : S₁ \ A₁ ∈ properNonemptySubsets (P.parts 0) := by
            rw [← hm_cast]; exact hT
          let T : pathEnd0Parts P := ⟨S₁ \ A₁, hT'⟩
          refine ⟨.inl (.inr (.inl (.inr T), 1)), .inl (.inr (.inl (.inr T), 0)), Subtype.ext ?_,
            Subtype.ext ?_, Or.inr (Or.inl ⟨.inl (.inr T), 1, 0, rfl, rfl, by decide⟩)⟩
          · rw [pathToSet_end0_one_val]; dsimp only [T]; rw [← hm_cast, ← hm_succ]
            change (S₁ \ (S₁ \ A₁)) ∪ S₂ = A.1
            rw [Finset.sdiff_sdiff_eq_self Finset.inter_subset_right, ← h2full, ← hA_dec]
          · rw [pathToSet_end0_zero_val]
            change S₁ \ A₁ = B.1
            rw [hB_eq, hA_dec, h2full, disjoint_sdiff_union_compl hdisj
              Finset.inter_subset_right le_rfl, Finset.sdiff_self, Finset.union_empty]
        · let i : Fin (P.n - 1) := ⟨m.val - 1, by omega⟩
          have hm_cast : (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) = m.castSucc :=
            Fin.ext (by simp [i]; omega)
          have hm_succ : (⟨i.val + 2, by omega⟩ : Fin (P.n + 1)) = m.succ :=
            Fin.ext (by simp [i]; omega)
          have hT' : S₁ \ A₁ ∈ properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩) := by
            rw [hm_cast]; exact hT
          let T : pathP3Parts P i := ⟨S₁ \ A₁, hT'⟩
          refine ⟨.inr (⟨i, T⟩, 2), .inr (⟨i, T⟩, 1), Subtype.ext ?_, Subtype.ext ?_,
            Or.inr (Or.inr ⟨i, T, 2, 1, rfl, rfl, by decide⟩)⟩
          · rw [pathToSet_p3_two_val]; dsimp only [T]; rw [hm_cast, hm_succ]
            change (S₁ \ (S₁ \ A₁)) ∪ S₂ = A.1
            rw [Finset.sdiff_sdiff_eq_self Finset.inter_subset_right, ← h2full, ← hA_dec]
          · rw [pathToSet_p3_one_val]
            change S₁ \ A₁ = B.1
            rw [hB_eq, hA_dec, h2full, disjoint_sdiff_union_compl hdisj
              Finset.inter_subset_right le_rfl, Finset.sdiff_self, Finset.union_empty]
      · let Q : pathK2Pairs P m := ⟨{A₁ ∪ A₂, (S₁ \ A₁) ∪ (S₂ \ A₂)},
          mem_mixedComplPairs_iff.mpr ⟨A₁, mem_properNonemptySubsets_iff.mpr
            ⟨hA₁, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, h1full⟩⟩,
          A₂, mem_properNonemptySubsets_iff.mpr
            ⟨hA₂, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, h2full⟩⟩, rfl⟩⟩
        have hp := pathK2Rep_props P m Q
        have hpair : Q.1 = {pathK2Rep P m Q 0, pathK2Rep P m Q 1} := by
          rw [mixedComplPairs_pair_eq hdisj Q.2 hp.1, ← pathInc P m, ← pathK2Rep_one P m Q]
        have hAelem : A.1 = pathK2Rep P m Q 0 ∨ A.1 = pathK2Rep P m Q 1 := by
          simpa [hpair] using (show A.1 ∈ Q.1 by rw [hA_dec]; exact Finset.mem_insert_self _ _)
        rcases hAelem with h0 | h1
        · refine ⟨.inl (.inr (.inl (.inl ⟨m, Q⟩), 0)), .inl (.inr (.inl (.inl ⟨m, Q⟩), 1)),
            Subtype.ext ?_, Subtype.ext ?_,
            Or.inr (Or.inl ⟨.inl (.inl ⟨m, Q⟩), 0, 1, rfl, rfl, by decide⟩)⟩
          · rw [pathToSet_k2_val]; exact h0.symm
          · rw [pathToSet_k2_val, pathK2Rep_one P m Q, hB_eq, ← hinc, h0]
        · refine ⟨.inl (.inr (.inl (.inl ⟨m, Q⟩), 1)), .inl (.inr (.inl (.inl ⟨m, Q⟩), 0)),
            Subtype.ext ?_, Subtype.ext ?_,
            Or.inr (Or.inl ⟨.inl (.inl ⟨m, Q⟩), 1, 0, rfl, rfl, by decide⟩)⟩
          · rw [pathToSet_k2_val]; exact h1.symm
          · rw [pathToSet_k2_val, hB_eq, ← hinc, h1, ← hp.2.2.2.1,
              Finset.union_sdiff_cancel_right hp.2.2.1]
  · have hA1 : A.1 = A₁ := by
      rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₂, Finset.union_empty]
    by_cases h1full : A₁ = S₁
    · refine ⟨.inl (.inl m.castSucc), .inl (.inl m.succ), Subtype.ext ?_, Subtype.ext ?_,
        Or.inl ⟨m.castSucc, m.succ, rfl, rfl, ?_⟩⟩
      · rw [pathToSet_part, pathPartIdx_coe]; exact (hA1.trans h1full).symm
      · rw [pathToSet_part, pathPartIdx_coe, hB_eq, hA1, h1full,
          Finset.union_sdiff_cancel_left hdisj]
      · rw [SimpleGraph.pathGraph_adj]; left; simp
    · have hTp : A.1 ∈ properNonemptySubsets S₁ := mem_properNonemptySubsets_iff.mpr
        ⟨hAne, Finset.ssubset_iff_subset_ne.mpr ⟨hA1 ▸ Finset.inter_subset_right, hA1 ▸ h1full⟩⟩
      by_cases hm0 : m.val = 0
      · have hm_cast : m.castSucc = 0 := Fin.ext hm0
        have hm_succ : m.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hm0])
        have hTp' : A.1 ∈ properNonemptySubsets (P.parts 0) := by
          rw [← hm_cast]; exact hTp
        let T : pathEnd0Parts P := ⟨A.1, hTp'⟩
        refine ⟨.inl (.inr (.inl (.inr T), 0)), .inl (.inr (.inl (.inr T), 1)), Subtype.ext ?_,
          Subtype.ext ?_, Or.inr (Or.inl ⟨.inl (.inr T), 0, 1, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_end0_zero_val]
        · rw [pathToSet_end0_one_val]; dsimp only [T]; rw [← hm_cast, ← hm_succ]
          change (S₁ \ A.1) ∪ S₂ = B.1
          rw [hB_eq, union_sdiff_subset_left hdisj (hA1 ▸ Finset.inter_subset_right)]
      · let i : Fin (P.n - 1) := ⟨m.val - 1, by omega⟩
        have hm_cast : (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) = m.castSucc :=
          Fin.ext (by simp [i]; omega)
        have hm_succ : (⟨i.val + 2, by omega⟩ : Fin (P.n + 1)) = m.succ :=
          Fin.ext (by simp [i]; omega)
        have hTp' : A.1 ∈ properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩) := by
          rw [hm_cast]; exact hTp
        let T : pathP3Parts P i := ⟨A.1, hTp'⟩
        refine ⟨.inr (⟨i, T⟩, 1), .inr (⟨i, T⟩, 2), Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inr ⟨i, T, 1, 2, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_p3_one_val]
        · rw [pathToSet_p3_two_val]; dsimp only [T]; rw [hm_cast, hm_succ]
          change (S₁ \ A.1) ∪ S₂ = B.1
          rw [hB_eq, union_sdiff_subset_left hdisj (hA1 ▸ Finset.inter_subset_right)]
  · have hA2 : A.1 = A₂ := by
      rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₁, Finset.empty_union]
    by_cases h2full : A₂ = S₂
    · refine ⟨.inl (.inl m.succ), .inl (.inl m.castSucc), Subtype.ext ?_, Subtype.ext ?_,
        Or.inl ⟨m.succ, m.castSucc, rfl, rfl, ?_⟩⟩
      · rw [pathToSet_part, pathPartIdx_coe]; exact (hA2.trans h2full).symm
      · rw [pathToSet_part, pathPartIdx_coe, hB_eq, hA2, h2full,
          Finset.union_sdiff_cancel_right hdisj]
      · rw [SimpleGraph.pathGraph_adj]; right; simp
    · have hTp : A.1 ∈ properNonemptySubsets S₂ := mem_properNonemptySubsets_iff.mpr
        ⟨hAne, Finset.ssubset_iff_subset_ne.mpr ⟨hA2 ▸ Finset.inter_subset_right, hA2 ▸ h2full⟩⟩
      by_cases hm_last : m.val + 1 = P.n
      · have hm_cast : m.castSucc = ⟨P.n - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hm_succ : m.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext hm_last
        have hTp' : A.1 ∈ properNonemptySubsets (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) := by
          rw [← hm_succ]; exact hTp
        let T : pathEndNParts P := ⟨A.1, hTp'⟩
        refine ⟨.inl (.inr (.inr T, 0)), .inl (.inr (.inr T, 1)), Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inl ⟨.inr T, 0, 1, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_endN_zero_val]
        · rw [pathToSet_endN_one_val]; dsimp only [T]; rw [← hm_cast, ← hm_succ]
          change S₁ ∪ (S₂ \ A.1) = B.1
          rw [hB_eq, union_sdiff_subset_right hdisj (hA2 ▸ Finset.inter_subset_right)]
      · let i : Fin (P.n - 1) := ⟨m.val, by omega⟩
        have hm_cast : (⟨i.val, by omega⟩ : Fin (P.n + 1)) = m.castSucc := Fin.ext rfl
        have hm_succ : (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) = m.succ := Fin.ext rfl
        have hTp' : A.1 ∈ properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩) := by
          rw [hm_succ]; exact hTp
        let T : pathP3Parts P i := ⟨A.1, hTp'⟩
        refine ⟨.inr (⟨i, T⟩, 1), .inr (⟨i, T⟩, 0), Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inr ⟨i, T, 1, 0, rfl, rfl, by decide⟩)⟩
        · rw [pathToSet_p3_one_val]
        · rw [pathToSet_p3_zero_val]; dsimp only [T]; rw [hm_cast, hm_succ]
          change S₁ ∪ (S₂ \ A.1) = B.1
          rw [hB_eq, union_sdiff_subset_right hdisj (hA2 ▸ Finset.inter_subset_right)]
  · exact absurd (by rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₁,
      Finset.not_nonempty_iff_eq_empty.mp hA₂, Finset.empty_union]) hAne.ne_empty

/-- Surjectivity of `pathToSet P`. -/
theorem pathToSet_surjective (P : UnifiedPath H) : Function.Surjective (pathToSet P) := by
  classical
  intro A
  have hAsub : ∃ m : Fin P.n, A.1.Nonempty ∧ A.1 ⊂ H.inc (P.edges m) := by
    rcases mem_unifiedIndex_iff.mp A.2 with ⟨v, hv, hAv⟩ | ⟨e, he, hAne, hsub⟩
    · obtain ⟨e, he, hve⟩ := P.verts_covered v hv
      obtain ⟨m, rfl⟩ := P.edges_cover e he
      have hne : m.castSucc ≠ m.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
      have h2 : 2 ≤ #(H.inc (P.edges m)) := by
        rw [pathInc P m, Finset.card_union_of_disjoint (P.parts_pairwise_disjoint hne)]
        exact Nat.add_le_add (Finset.card_pos.mpr (P.parts_nonempty _))
          (Finset.card_pos.mpr (P.parts_nonempty _))
      refine ⟨m, hAv ▸ Finset.singleton_nonempty v, Finset.ssubset_iff_subset_ne.mpr
        ⟨hAv ▸ Finset.singleton_subset_iff.mpr hve, fun heq ↦ by
          have hc : #A.1 = 1 := by rw [hAv, Finset.card_singleton]
          rw [heq] at hc; omega⟩⟩
    · obtain ⟨m, rfl⟩ := P.edges_cover e he; exact ⟨m, hAne, hsub⟩
  rcases hAsub with ⟨m, _, hAsub⟩
  let B : unifiedIndex H := ⟨H.inc (P.edges m) \ A.1, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨P.edges m, P.edges_mem m, Finset.sdiff_nonempty.mpr hAsub.not_subset,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
        obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex A.2
        exact (Finset.mem_sdiff.mp (heq ▸ hAsub.subset hx)).2 hx⟩⟩)⟩
  obtain ⟨u, _, hu, _⟩ := path_pair_classify P m (B := B) disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset hAsub.subset)
  exact ⟨u, hu⟩

/-- Exact associated-graph decomposition isomorphism for any unified path `P` (`Part1.tex`, lines
708--723). -/
theorem assocGraph_unifiedPath_iso (P : UnifiedPath H) :
    Nonempty (assocGraph H ≃g
      SimpleGraph.pathGraph (P.n + 1) ⊕g
        graphCopies (pathK2Count P) (SimpleGraph.pathGraph 2) ⊕g
        graphCopies (pathP3Count P) (SimpleGraph.pathGraph 3)) := by
  classical
  have hn := P.two_le_n
  have hcardK2 : Fintype.card (PathK2Idx P) = pathK2Count P := by
    convert card_pathK2Idx P
  have hcardP3 : Fintype.card (Σ i : Fin (P.n - 1), pathP3Parts P i) = pathP3Count P := by
    convert card_pathP3Idx P
  let eK2 : PathK2Idx P ≃ Fin (pathK2Count P) := Fintype.equivFinOfCardEq hcardK2
  let eP3 : (Σ i : Fin (P.n - 1), pathP3Parts P i) ≃ Fin (pathP3Count P) :=
    Fintype.equivFinOfCardEq hcardP3
  let eDom :
      (Fin (P.n + 1) ⊕ PathK2Idx P × Fin 2) ⊕
          (Σ i : Fin (P.n - 1), pathP3Parts P i) × Fin 3 ≃
        (Fin (P.n + 1) ⊕ Fin (pathK2Count P) × Fin 2) ⊕ Fin (pathP3Count P) × Fin 3 :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr eK2 (Equiv.refl _)))
      (Equiv.prodCongr eP3 (Equiv.refl _))
  let hbij : Function.Bijective (pathToSet P) :=
    ⟨pathToSet_injective P, pathToSet_surjective P⟩
  let eVert :
      (Fin (P.n + 1) ⊕ Fin (pathK2Count P) × Fin 2) ⊕ Fin (pathP3Count P) × Fin 3 ≃
        unifiedIndex H :=
    eDom.symm.trans (Equiv.ofBijective (pathToSet P) hbij)
  let G_rhs := SimpleGraph.pathGraph (P.n + 1) ⊕g
    graphCopies (pathK2Count P) (SimpleGraph.pathGraph 2) ⊕g
    graphCopies (pathP3Count P) (SimpleGraph.pathGraph 3)
  have hedge_adj : ∀ (i : Fin P.n) {A B : Finset V},
      Disjoint A B → A ∪ B = H.inc (P.edges i) → 1 ≤ edgeMult H (A ∪ B) := by
    intro i A B _ hun
    apply Nat.succ_le_of_lt
    rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
    exact ⟨P.edges i, P.edges_mem i, hun.symm⟩
  have h_adj_fwd : ∀ u v, G_rhs.Adj (eDom u) (eDom v) →
      (assocGraph H).Adj (pathToSet P u) (pathToSet P v) := by
    intro u v huv
    rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
    refine ⟨(pathToSet P u).2, (pathToSet P v).2, ?_⟩
    rcases u with (j₁ | ⟨K₁, b₁⟩) | ⟨⟨i₁, T₁⟩, b₁⟩ <;>
        rcases v with (j₂ | ⟨K₂, b₂⟩) | ⟨⟨i₂, T₂⟩, b₂⟩ <;>
        simp only [eDom, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          Equiv.prodCongr_apply, Prod.map_apply, G_rhs, SimpleGraph.sum_adj] at huv
    · rw [SimpleGraph.pathGraph_adj] at huv
      have hne : j₁ ≠ j₂ := by rintro rfl; omega
      rw [pathToSet_part, pathPartIdx_coe, pathToSet_part, pathPartIdx_coe]
      refine ⟨P.parts_pairwise_disjoint hne, ?_⟩
      rcases huv with h | h
      · let m : Fin P.n := ⟨j₁.val, by omega⟩
        have h1 : m.castSucc = j₁ := Fin.ext rfl
        have h2 : m.succ = j₂ := Fin.ext h
        have hinc : P.parts j₁ ∪ P.parts j₂ = H.inc (P.edges m) := by
          rw [pathInc P m, h1, h2]
        exact hinc ▸ hedge_adj m (P.parts_pairwise_disjoint hne) hinc
      · let m : Fin P.n := ⟨j₂.val, by omega⟩
        have h1 : m.castSucc = j₂ := Fin.ext rfl
        have h2 : m.succ = j₁ := Fin.ext h
        have hinc : P.parts j₁ ∪ P.parts j₂ = H.inc (P.edges m) := by
          rw [pathInc P m, h1, h2, Finset.union_comm]
        exact hinc ▸ hedge_adj m (P.parts_pairwise_disjoint hne) hinc
    · simp only [graphCopies_adj, Equiv.apply_eq_iff_eq] at huv
      rcases huv with ⟨rfl, hpath⟩
      rw [SimpleGraph.pathGraph_adj] at hpath
      rcases K₁ with (⟨i, Q⟩ | T) | T
      · have hp := pathK2Rep_props P i Q
        rw [pathToSet_k2_val, pathToSet_k2_val]
        rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
          simp at hpath
        · exact ⟨hp.2.2.1, hedge_adj i hp.2.2.1 hp.2.2.2.1⟩
        · exact ⟨hp.2.2.1.symm, hedge_adj i hp.2.2.1.symm
            ((Finset.union_comm (pathK2Rep P i Q 1) (pathK2Rep P i Q 0)).trans hp.2.2.2.1)⟩
      · have hT := mem_properNonemptySubsets_iff.mp T.2
        let e₀ : Fin P.n := ⟨0, by omega⟩
        have hinc : H.inc (P.edges e₀) = P.parts 0 ∪ P.parts ⟨1, by omega⟩ := by
          rw [pathInc P e₀]; rfl
        have hd01 : (0 : Fin (P.n + 1)) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp at this
        have hdisj01 := P.parts_pairwise_disjoint hd01
        rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
          simp at hpath
        · rw [pathToSet_end0_zero_val, pathToSet_end0_one_val]
          have hd : Disjoint T.1 ((P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩) :=
            Finset.disjoint_union_right.mpr
              ⟨disjoint_sdiff_self_right, hdisj01.mono_left hT.2.subset⟩
          have hun : T.1 ∪ ((P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩) = H.inc (P.edges e₀) := by
            rw [hinc, ← Finset.union_assoc, Finset.union_sdiff_of_subset hT.2.subset]
          exact ⟨hd, hedge_adj e₀ hd hun⟩
        · rw [pathToSet_end0_one_val, pathToSet_end0_zero_val]
          have hd : Disjoint ((P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩) T.1 :=
            Finset.disjoint_union_left.mpr
              ⟨disjoint_sdiff_self_left, hdisj01.symm.mono_right hT.2.subset⟩
          have hun : ((P.parts 0 \ T.1) ∪ P.parts ⟨1, by omega⟩) ∪ T.1 = H.inc (P.edges e₀) := by
            rw [hinc, Finset.union_right_comm, Finset.sdiff_union_of_subset hT.2.subset]
          exact ⟨hd, hedge_adj e₀ hd hun⟩
      · have hT := mem_properNonemptySubsets_iff.mp T.2
        let en : Fin P.n := ⟨P.n - 1, by omega⟩
        have hcast : en.castSucc = ⟨P.n - 1, by omega⟩ := rfl
        have hsucc : en.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext (by simp [en]; omega)
        have hinc : H.inc (P.edges en) =
            P.parts ⟨P.n - 1, by omega⟩ ∪ P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ := by
          rw [pathInc P en, hcast, hsucc]
        have hdnn := P.parts_pairwise_disjoint (fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega :
            (⟨P.n - 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨P.n, Nat.lt_succ_self P.n⟩)
        rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
          simp at hpath
        · rw [pathToSet_endN_zero_val, pathToSet_endN_one_val]
          have hd : Disjoint T.1 (P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1)) :=
            Finset.disjoint_union_right.mpr
              ⟨hdnn.symm.mono_left hT.2.subset, disjoint_sdiff_self_right⟩
          have hun : T.1 ∪ (P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1)) = H.inc (P.edges en) := by
            rw [hinc, Finset.union_left_comm, Finset.union_sdiff_of_subset hT.2.subset]
          exact ⟨hd, hedge_adj en hd hun⟩
        · rw [pathToSet_endN_one_val, pathToSet_endN_zero_val]
          have hd : Disjoint (P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1)) T.1 :=
            Finset.disjoint_union_left.mpr
              ⟨hdnn.mono_right hT.2.subset, disjoint_sdiff_self_left⟩
          have hun : (P.parts ⟨P.n - 1, by omega⟩ ∪
              (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩ \ T.1)) ∪ T.1 = H.inc (P.edges en) := by
            rw [hinc, Finset.union_assoc, Finset.sdiff_union_of_subset hT.2.subset]
          exact ⟨hd, hedge_adj en hd hun⟩
    · simp only [graphCopies_adj, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff] at huv
      rcases huv with ⟨⟨rfl, heqT⟩, hpath⟩
      have hT_eq : T₁ = T₂ := eq_of_heq heqT
      subst hT_eq
      have hT := mem_properNonemptySubsets_iff.mp T₁.2
      rw [SimpleGraph.pathGraph_adj] at hpath
      let ep : Fin P.n := ⟨i₁.val, by omega⟩
      let en : Fin P.n := ⟨i₁.val + 1, by omega⟩
      have hincp : H.inc (P.edges ep) =
          P.parts ⟨i₁.val, by omega⟩ ∪ P.parts ⟨i₁.val + 1, by omega⟩ := by
        rw [pathInc P ep]; rfl
      have hincn : H.inc (P.edges en) =
          P.parts ⟨i₁.val + 1, by omega⟩ ∪ P.parts ⟨i₁.val + 2, by omega⟩ := by
        rw [pathInc P en]; rfl
      have hd1 := P.parts_pairwise_disjoint (fun h ↦ by
        have := congrArg Fin.val h; simp at this :
          (⟨i₁.val, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 1, by omega⟩)
      have hd2 := P.parts_pairwise_disjoint (fun h ↦ by
        have := congrArg Fin.val h; simp at this :
          (⟨i₁.val + 1, by omega⟩ : Fin (P.n + 1)) ≠ ⟨i₁.val + 2, by omega⟩)
      rcases fin3_eq_cases b₁ with rfl | rfl | rfl <;>
        rcases fin3_eq_cases b₂ with rfl | rfl | rfl <;> simp at hpath
      · rw [pathToSet_p3_zero_val, pathToSet_p3_one_val]
        have hd : Disjoint (P.parts ⟨i₁.val, by omega⟩ ∪
            (P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1)) T₁.1 :=
          Finset.disjoint_union_left.mpr
            ⟨hd1.mono_right hT.2.subset, disjoint_sdiff_self_left⟩
        have hun : (P.parts ⟨i₁.val, by omega⟩ ∪
            (P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1)) ∪ T₁.1 = H.inc (P.edges ep) := by
          rw [hincp, Finset.union_assoc, Finset.sdiff_union_of_subset hT.2.subset]
        exact ⟨hd, hedge_adj ep hd hun⟩
      · rw [pathToSet_p3_one_val, pathToSet_p3_zero_val]
        have hd : Disjoint T₁.1 (P.parts ⟨i₁.val, by omega⟩ ∪
            (P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1)) :=
          Finset.disjoint_union_right.mpr
            ⟨hd1.symm.mono_left hT.2.subset, disjoint_sdiff_self_right⟩
        have hun : T₁.1 ∪ (P.parts ⟨i₁.val, by omega⟩ ∪
            (P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1)) = H.inc (P.edges ep) := by
          rw [hincp, Finset.union_left_comm, Finset.union_sdiff_of_subset hT.2.subset]
        exact ⟨hd, hedge_adj ep hd hun⟩
      · rw [pathToSet_p3_one_val, pathToSet_p3_two_val]
        have hd : Disjoint T₁.1 ((P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1) ∪
            P.parts ⟨i₁.val + 2, by omega⟩) :=
          Finset.disjoint_union_right.mpr
            ⟨disjoint_sdiff_self_right, hd2.mono_left hT.2.subset⟩
        have hun : T₁.1 ∪ ((P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1) ∪
            P.parts ⟨i₁.val + 2, by omega⟩) = H.inc (P.edges en) := by
          rw [hincn, ← Finset.union_assoc, Finset.union_sdiff_of_subset hT.2.subset]
        exact ⟨hd, hedge_adj en hd hun⟩
      · rw [pathToSet_p3_two_val, pathToSet_p3_one_val]
        have hd : Disjoint ((P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1) ∪
            P.parts ⟨i₁.val + 2, by omega⟩) T₁.1 :=
          Finset.disjoint_union_left.mpr
            ⟨disjoint_sdiff_self_left, hd2.symm.mono_right hT.2.subset⟩
        have hun : ((P.parts ⟨i₁.val + 1, by omega⟩ \ T₁.1) ∪
            P.parts ⟨i₁.val + 2, by omega⟩) ∪ T₁.1 = H.inc (P.edges en) := by
          rw [hincn, Finset.union_right_comm, Finset.sdiff_union_of_subset hT.2.subset]
        exact ⟨hd, hedge_adj en hd hun⟩
  refine ⟨⟨eVert.symm, fun {A B} ↦ ?_⟩⟩
  have he_symm : ∀ w, eVert.symm (pathToSet P w) = eDom w := fun w ↦ by
    dsimp [eVert]
    change eDom ((Equiv.ofBijective (pathToSet P) hbij).symm
      ((Equiv.ofBijective (pathToSet P) hbij) w)) = eDom w
    rw [Equiv.symm_apply_apply]
  constructor
  · intro hadj
    obtain ⟨u, rfl⟩ := pathToSet_surjective P A
    obtain ⟨v, rfl⟩ := pathToSet_surjective P B
    rw [he_symm u, he_symm v] at hadj
    exact h_adj_fwd u v hadj
  · intro hadj
    obtain ⟨hd, e, he, hinc_e⟩ := exists_edge_of_assocGraph_adj hadj
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hinc_e
    obtain ⟨m, rfl⟩ := P.edges_cover e he
    obtain ⟨u, v, rfl, rfl, hcase⟩ := path_pair_classify P m hd hinc_e.symm
    rw [he_symm u, he_symm v]
    rcases hcase with ⟨j₁, j₂, rfl, rfl, hadjP⟩ | ⟨K, b₁, b₂, rfl, rfl, hne⟩ |
        ⟨i, T, b₁, b₂, rfl, rfl, hadj3⟩
    · simpa [eDom, G_rhs, SimpleGraph.sum_adj] using hadjP
    · have hadj2 : (SimpleGraph.pathGraph 2).Adj b₁ b₂ := by
        rw [SimpleGraph.pathGraph_adj]
        rcases fin2_eq_cases b₁ with rfl | rfl <;> rcases fin2_eq_cases b₂ with rfl | rfl <;>
          first | exact absurd rfl hne | decide
      simpa [eDom, G_rhs, SimpleGraph.sum_adj, graphCopies_adj] using hadj2
    · simpa [eDom, G_rhs, SimpleGraph.sum_adj, graphCopies_adj] using hadj3

end PathDecomposition

end Papers.arxiv_2411_07214
