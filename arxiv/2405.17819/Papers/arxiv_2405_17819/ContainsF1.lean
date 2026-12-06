module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.ContainsF1Prime

/-!
# `(P₂ + P₃, gem)`-Free Graphs Containing `F₁`

Chromatic and class-`\mathcal{C}` structure theorems for finite `(P₂ + P₃, gem)`-free graphs
containing an induced `F₁` from Arnab Char and T. Karthick, *An optimal chromatic bound for
($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`, Section 4.1, lines 578–671).

## Main declarations

- **Auxiliary partition sets**: `f1SetS1`, `f1SetS2`.
- **Structural and clique claims**:
  `claim_F1_isIndepSet_setX`, `claim_F1_AB_empty`, `claim_F1_setB_complete`,
  `claim_F1_clique_bound`, `claim_F1_chromaticNumber_le_of_setB_zero_or_four`,
  `claim_F1_chromaticNumber_le_of_setA_zero_setB_two`.
- **Main `F₁` theorem**:
  `inClassC_or_chromaticNumber_le_of_specialF1_embedding`,
  `inClassC_or_chromaticNumber_le_of_specialF1`.

## Source correspondence

- **Section 4.1, Theorem `\ref{thm:F1}` (lines 578–671)**:
  - Claim 1 (`\label{F3-X25}`, lines 585–588): `claim_F1_isIndepSet_setX`.
  - Claim 2 (`\label{F3-AB}`, lines 591–595): `claim_F1_AB_empty`.
  - Claim 3 (`\label{F3-BiXiZi}`, lines 598–602): `claim_F1_setB_complete`.
  - Claim 4 (`\label{F3-maxclq}`, lines 616–640): `claim_F1_clique_bound`.
  - Claim 5 (`\label{F3-B15}`, lines 644–654):
    `claim_F1_chromaticNumber_le_of_setB_zero_or_four`.
  - Claim 6 (`\label{F3-A1B3}`, lines 656–665):
    `claim_F1_chromaticNumber_le_of_setA_zero_setB_two`.
  - Theorem `\ref{thm:F1}` (lines 578–580, 670–671):
    `inClassC_or_chromaticNumber_le_of_specialF1_embedding`,
    `inClassC_or_chromaticNumber_le_of_specialF1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Internal Induced-Subgraph, Clique, and Coloring Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma not_p2p3_f1m (hG : IsP2P3GemFree G)
    (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃) (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hG.1).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

private lemma not_gem_f1m (hG : IsP2P3GemFree G) (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

private lemma fin5_cases_f1m (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma fin5_zero_add_f1m (i : Fin 5) : (0 : Fin 5) + i = i := zero_add i
private lemma fin5_one_add_f1m (i : Fin 5) : (1 : Fin 5) + i = i + 1 := add_comm 1 i
private lemma fin5_two_add_f1m (i : Fin 5) : (2 : Fin 5) + i = i + 2 := add_comm 2 i
private lemma fin5_three_add_f1m (i : Fin 5) : (3 : Fin 5) + i = i - 2 := by
  fin_cases i <;> decide
private lemma fin5_four_add_f1m (i : Fin 5) : (4 : Fin 5) + i = i - 1 := by
  fin_cases i <;> decide

private lemma indep_sub_f1m {S T : Set V} (h : G.IsIndepSet T) (hST : S ⊆ T) : G.IsIndepSet S :=
  fun _ hu _ hv ↦ h (hST hu) (hST hv)

private lemma exists_isClique_ncard_eq_cliqueNum (S : Set V) :
    ∃ K : Set V, K ⊆ S ∧ G.IsClique K ∧ K.ncard = (G.induce S).cliqueNum := by
  classical
  obtain ⟨K₀, hK₀⟩ := (G.induce S).exists_isNClique_cliqueNum
  refine ⟨Subtype.val '' (K₀ : Set S), ?_, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩; exact a.2
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hK₀.isClique ha hb (Subtype.coe_ne_coe.mp hne)
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hK₀.card_eq]

private lemma cliqueNum_induce_mono_f1m [Finite V] {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).cliqueNum ≤ (G.induce T).cliqueNum := by
  obtain ⟨K, hKS, hKclq, hKcard⟩ := exists_isClique_ncard_eq_cliqueNum (G := G) S
  calc (G.induce S).cliqueNum = (G.induce K).cliqueNum := by
        rw [cliqueNum_induce_eq_ncard_of_isClique hKclq, hKcard]
    _ ≤ (G.induce T).cliqueNum := by
        classical
        obtain ⟨s, hs⟩ := (G.induce K).exists_isNClique_cliqueNum
        let f : K ↪ T := ⟨fun x ↦ ⟨x.1, hST (hKS x.2)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        have hcl : (G.induce T).IsClique ((s.map f : Finset T) : Set T) := by
          intro x hx y hy hne
          simp only [Finset.coe_map, Set.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          exact hs.isClique ha hb fun h ↦ hne (congrArg f h)
        have hle := hcl.card_le_cliqueNum
        rwa [Finset.card_map, hs.card_eq] at hle

private lemma chromaticNumber_induce_mono_f1m {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).chromaticNumber ≤ (G.induce T).chromaticNumber := by
  by_cases hT : (G.induce T).chromaticNumber = ⊤
  · simp [hT]
  · have hom : G.induce S →g G.induce T := ⟨fun x ↦ ⟨x.1, hST x.2⟩, id⟩
    have hle := ((colorable_of_chromaticNumber_ne_top hT).of_hom hom).chromaticNumber_le
    rwa [ENat.natCast_toNat hT] at hle

private lemma chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m [Finite V] {S : Set V}
    (hS : G.IsClique S) :
    (G.induce S).chromaticNumber = (G.induce S).cliqueNum := by
  refine chromaticNumber_eq_cliqueNum_of_pathGraph_three_free ((isInducedSubgraphFree_iff _ _).mpr
    ⟨fun f ↦ ?_⟩)
  have hne : (f 0).1 ≠ (f 2).1 := fun h ↦ absurd (f.injective (Subtype.ext h)) (by decide)
  exact mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
    (hS (f 0).2 (f 2).2 hne)

private lemma cliqueNum_induce_empty_f1m : (G.induce (∅ : Set V)).cliqueNum = 0 := by
  obtain ⟨K, hK⟩ := (G.induce (∅ : Set V)).exists_isNClique_cliqueNum
  rw [← hK.card_eq, Finset.eq_empty_of_isEmpty K, Finset.card_empty]

private lemma cliqueNum_induce_singleton_f1m (v : V) : (G.induce ({v} : Set V)).cliqueNum = 1 := by
  rw [cliqueNum_induce_eq_ncard_of_isClique (isClique_singleton v), Set.ncard_singleton]

private lemma cliqueNum_induce_pair_of_adj_f1m {u v : V} (hadj : G.Adj u v) :
    (G.induce ({u, v} : Set V)).cliqueNum = 2 := by
  have hcl : G.IsClique ({u, v} : Set V) := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    exacts [absurd rfl hne, hadj, hadj.symm, absurd rfl hne]
  rw [cliqueNum_induce_eq_ncard_of_isClique hcl, Set.ncard_pair hadj.ne]

private lemma two_le_cliqueNum_induce_of_adj_f1m [Finite V] {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    2 ≤ (G.induce S).cliqueNum := by
  have hsub : ({u, v} : Set V) ⊆ S := by rintro x (rfl | rfl) <;> assumption
  exact (cliqueNum_induce_pair_of_adj_f1m hadj).symm.le.trans (cliqueNum_induce_mono_f1m hsub)

private lemma chromaticNumber_induce_c23 [Finite V] (c : cycleGraph 5 ↪g G) :
    (G.induce ({c 2, c 3} : Set V)).chromaticNumber = (2 : ℕ∞) := by
  have hadj : G.Adj (c 2) (c 3) := cycleFive_adj_add_one c 2
  have hcl : G.IsClique ({c 2, c 3} : Set V) := by
    rintro u (rfl | rfl) v (rfl | rfl) hne
    exacts [absurd rfl hne, hadj, hadj.symm, absurd rfl hne]
  rw [chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m hcl,
    cliqueNum_induce_pair_of_adj_f1m hadj]
  rfl

private lemma chromaticNumber_induce_three_le_max_f1m {S₁ S₂ S₃ : Set V}
    (h12 : AreAnticomplete G S₁ S₂) (h13 : AreAnticomplete G S₁ S₃)
    (h23 : AreAnticomplete G S₂ S₃) :
    (G.induce (S₁ ∪ S₂ ∪ S₃)).chromaticNumber ≤
      max (max (G.induce S₁).chromaticNumber (G.induce S₂).chromaticNumber)
        (G.induce S₃).chromaticNumber :=
  (chromaticNumber_induce_union_le_max_of_areAnticomplete
    (areAnticomplete_union_left.mpr ⟨h13, h23⟩)).trans
    (max_le_max_right _ (chromaticNumber_induce_union_le_max_of_areAnticomplete h12))

private lemma chromaticNumber_le_of_three_cover_f1m {S₁ S₂ S₃ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃) :
    G.chromaticNumber ≤
      (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
        (G.induce S₃).chromaticNumber :=
  (chromaticNumber_le_add_of_univ_subset hcov).trans
    (add_le_add chromaticNumber_induce_union_le le_rfl)

private lemma chromaticNumber_le_of_four_cover_f1m {S₁ S₂ S₃ S₄ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄) :
    G.chromaticNumber ≤
      (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
        (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber :=
  (chromaticNumber_le_add_of_univ_subset hcov).trans
    (add_le_add
      (chromaticNumber_induce_union_le.trans (add_le_add chromaticNumber_induce_union_le le_rfl))
      le_rfl)

private lemma isIndepSet_pair_nonadj_f1m (c : cycleGraph 5 ↪g G) {i j : Fin 5}
    (hn : ¬ (cycleGraph 5).Adj i j) :
    G.IsIndepSet ({c i, c j} : Set V) := by
  rintro u (rfl | rfl) v (rfl | rfl) hne
  exacts [absurd rfl hne, mt c.map_adj_iff.mp hn, mt c.map_adj_iff.mp (fun h ↦ hn h.symm),
    absurd rfl hne]

private lemma mem_setY_zero_of_adj_f1m {c : cycleGraph 5 ↪g G} {y : V}
    (hne : ∀ i : Fin 5, y ≠ c i)
    (h4 : G.Adj y (c 4)) (h0 : G.Adj y (c 0)) (h1 : G.Adj y (c 1))
    (hn2 : ¬ G.Adj y (c 2)) (hn3 : ¬ G.Adj y (c 3)) :
    y ∈ setY c 0 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  fin_cases j
  exacts [iff_of_true h0 (by decide), iff_of_true h1 (by decide),
    iff_of_false hn2 (by decide), iff_of_false hn3 (by decide), iff_of_true h4 (by decide)]

private lemma areComplete_setR_zero_singleton_one (c : cycleGraph 5 ↪g G) :
    AreComplete G (setR c 0) {c 1} := by
  rw [areComplete_singleton_right]
  rintro u (hu | rfl)
  exacts [(hu.2 1).mpr (.inr (.inr rfl)), cycleFive_adj_add_one c 0]

private lemma cliqueNum_setR_zero_add_one_le [Finite V] (c : cycleGraph 5 ↪g G) :
    (G.induce (setR c 0)).cliqueNum + 1 ≤ G.cliqueNum := by
  have h := cliqueNum_induce_add_le_cliqueNum (areComplete_setR_zero_singleton_one (G := G) c)
  rwa [cliqueNum_induce_singleton_f1m (c 1)] at h

end Helpers

/-! ### 2. `(F₁', F₁'')`-Free Emptiness and Structural Claims 1–3 -/

section ClaimsOneToThree

variable {V : Type*} {G : SimpleGraph V}

private lemma setY_other_empty_of_F1Prime_DoublePrime_free (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) :
    setY c 1 = ∅ ∧ setY c 2 = ∅ ∧ setY c 3 = ∅ ∧ setY c 4 = ∅ := by
  have h1 : ∀ c' : cycleGraph 5 ↪g G, (setY c' 0).Nonempty → setY c' 1 = ∅ := by
    rintro c' ⟨y₁, hy₁⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro y₂ hy₂
    exact ((isInducedSubgraphFree_iff G specialF1Prime).mp hF1').false
      (specialF1PrimeEmbedding c' y₁ y₂
        ((hy₁.2 4).mpr (.inl rfl)) ((hy₁.2 0).mpr (.inr (.inl rfl)))
        ((hy₁.2 1).mpr (.inr (.inr rfl)))
        (mt (hy₁.2 2).mp (by decide)) (mt (hy₁.2 3).mp (by decide))
        ((hy₂.2 0).mpr (.inl rfl)) ((hy₂.2 1).mpr (.inr (.inl rfl)))
        ((hy₂.2 2).mpr (.inr (.inr rfl)))
        (mt (hy₂.2 3).mp (by decide)) (mt (hy₂.2 4).mp (by decide))
        ((lem_YZ_M3 hG c' 0).2 hy₁ (.inl (.inl (.inl (.inl (.inl hy₂)))))))
  have h2 : ∀ c' : cycleGraph 5 ↪g G, (setY c' 0).Nonempty → setY c' 2 = ∅ := by
    rintro c' ⟨y₁, hy₁⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro y₃ hy₃
    exact ((isInducedSubgraphFree_iff G specialF1DoublePrime).mp hF1'').false
      (specialF1DoublePrimeEmbedding c' y₁ y₃
        ((hy₁.2 4).mpr (.inl rfl)) ((hy₁.2 0).mpr (.inr (.inl rfl)))
        ((hy₁.2 1).mpr (.inr (.inr rfl)))
        (mt (hy₁.2 2).mp (by decide)) (mt (hy₁.2 3).mp (by decide))
        (mt (hy₃.2 0).mp (by decide)) ((hy₃.2 1).mpr (.inl rfl))
        ((hy₃.2 2).mpr (.inr (.inl rfl))) ((hy₃.2 3).mpr (.inr (.inr rfl)))
        (mt (hy₃.2 4).mp (by decide))
        (lem_YZ_M4 hG c' 0 hy₁ (.inl (.inl hy₃))))
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hY0R : (setY cR 0).Nonempty := by rw [setY_comp_cycleFiveReflect]; exact hY0
  have h4 := h1 cR hY0R; rw [setY_comp_cycleFiveReflect] at h4
  have h3 := h2 cR hY0R; rw [setY_comp_cycleFiveReflect] at h3
  exact ⟨h1 c hY0, h2 c hY0, h3, h4⟩

private lemma mem_f1_reduced_parts (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) (v : V) :
    v = c 0 ∨ v = c 1 ∨ v = c 2 ∨ v = c 3 ∨ v = c 4 ∨
      v ∈ setA c 0 ∨ v ∈ setA c 1 ∨ v ∈ setA c 2 ∨ v ∈ setA c 3 ∨ v ∈ setA c 4 ∨
      v ∈ setB c 0 ∨ v ∈ setB c 2 ∨ v ∈ setB c 4 ∨
      v ∈ setX c 0 ∨ v ∈ setX c 1 ∨ v ∈ setX c 4 ∨
      v ∈ setY c 0 ∨ v ∈ setZ c 0 ∨ v ∈ setZ c 2 ∨ v ∈ setZ c 3 ∨ v ∈ setT c := by
  have hM1 := (lem_YZ_M1 hG c 0).resolve_left hY0.ne_empty
  have hZ1 : setZ c 1 = ∅ := (lem_YZ_M2 hG c 1).resolve_right fun h ↦
    hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
  have hZ4 : setZ c 4 = ∅ := (lem_YZ_M2 hG c 4).resolve_right fun h ↦
    hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
      Set.subset_union_right _))
  obtain ⟨hY1, hY2, hY3, hY4⟩ := setY_other_empty_of_F1Prime_DoublePrime_free hG hF1' hF1'' c hY0
  rcases mem_cycleFive_partition hG c v with
      ⟨i, rfl⟩ | hAv | hBv | hXv | hYv | hZv | hTv
  · rcases fin5_cases_f1m i with rfl | rfl | rfl | rfl | rfl <;> tauto
  · obtain ⟨i, hi⟩ := mem_unionA.mp hAv
    rcases fin5_cases_f1m i with rfl | rfl | rfl | rfl | rfl <;> tauto
  · obtain ⟨i, hi⟩ := mem_unionB.mp hBv
    fin_cases i
    · tauto
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1 v (.inl (.inl (.inl hi)))).elim
    · tauto
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1 v (.inl (.inl (.inr hi)))).elim
    · tauto
  · obtain ⟨i, hi⟩ := mem_unionX.mp hXv
    fin_cases i
    · tauto
    · tauto
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1 v (.inl (.inr hi))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1 v (.inr hi)).elim
    · tauto
  · obtain ⟨i, hi⟩ := mem_unionY.mp hYv
    rcases fin5_cases_f1m i with rfl | rfl | rfl | rfl | rfl
    · tauto
    · rw [hY1] at hi; exact hi.elim
    · rw [hY2] at hi; exact hi.elim
    · rw [hY3] at hi; exact hi.elim
    · rw [hY4] at hi; exact hi.elim
  · obtain ⟨i, hi⟩ := mem_unionZ.mp hZv
    rcases fin5_cases_f1m i with rfl | rfl | rfl | rfl | rfl
    · tauto
    · rw [hZ1] at hi; exact hi.elim
    · tauto
    · tauto
    · rw [hZ4] at hi; exact hi.elim
  · tauto

/-- In an `F₁'`-free `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, both `setX c 1` and
`setX c 4` are independent sets. -/
theorem claim_F1_isIndepSet_setX (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    G.IsIndepSet (setX c 1) ∧ G.IsIndepSet (setX c 4) := by
  refine ⟨claim_F12_isIndepSet_setX_one hG hF1' c hY0, ?_⟩
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hR := claim_F12_isIndepSet_setX_one hG hF1' cR
    (by rw [setY_comp_cycleFiveReflect]; exact hY0)
  rwa [setX_comp_cycleFiveReflect] at hR

/-- Around an induced `C₅` in a `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, at least
one of `setA c 0 ∪ setB c 0 ∪ setB c 4` and `setA c 2 ∪ setA c 3` is empty. -/
theorem claim_F1_AB_empty (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    (setA c 0 ∪ setB c 0 ∪ setB c 4) = ∅ ∨ (setA c 2 ∪ setA c 3) = ∅ := by
  obtain ⟨y, hy⟩ := hY0
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ y' ∈ setY c' 0,
      ∀ u ∈ setA c' 0 ∪ setB c' 4, ∀ w ∈ setA c' 2 ∪ setA c' 3, False := by
    intro c' y' hy' u hu w hw
    have hwu : G.Adj w u := ato_O2 hG c' 0 hw (hu.elim
      (fun h ↦ .inl (.inl (.inl h))) (fun h ↦ .inl (.inl (.inr h))))
    have hwy : G.Adj w y' := ato_O2 hG c' 0 hw (.inr hy')
    have hyu : G.Adj y' u := (lem_YZ_M3 hG c' 0).2 hy' (hu.elim
      (fun h ↦ .inl (.inl (.inl (.inl (.inr h)))))
      (fun h ↦ .inl (.inl (.inr h))))
    have hu0 : G.Adj u (c' 0) :=
      hu.elim (fun h ↦ (h.2 0).mpr rfl) (fun h ↦ (h.2 0).mpr (.inr rfl))
    have hnu1 : ¬ G.Adj u (c' 1) :=
      hu.elim (fun h ↦ mt (h.2 1).mp (by decide)) (fun h ↦ mt (h.2 1).mp (by decide))
    have hnw0 : ¬ G.Adj w (c' 0) :=
      hw.elim (fun h ↦ mt (h.2 0).mp (by decide)) (fun h ↦ mt (h.2 0).mp (by decide))
    have hnw1 : ¬ G.Adj w (c' 1) :=
      hw.elim (fun h ↦ mt (h.2 1).mp (by decide)) (fun h ↦ mt (h.2 1).mp (by decide))
    have hw_out : w ∉ Set.range c' := hw.elim And.left And.left
    have hu_out : u ∉ Set.range c' := hu.elim And.left And.left
    exact not_gem_f1m hG y' w u (c' 0) (c' 1)
      (fun h ↦ hw_out ⟨0, h.symm⟩) (fun h ↦ hw_out ⟨1, h.symm⟩) (fun h ↦ hu_out ⟨1, h.symm⟩)
      hwy.symm hyu ((hy'.2 0).mpr (.inr (.inl rfl))) ((hy'.2 1).mpr (.inr (.inr rfl)))
      hwu hu0 (cycleFive_adj_add_one c' 0) hnw0 hnw1 hnu1
  by_contra hne
  push Not at hne
  obtain ⟨⟨u, (hu0 | huB0) | huB4⟩, ⟨w, hw⟩⟩ := hne
  · exact half c y hy u (.inl hu0) w hw
  · let cR := c.comp cycleFiveReflect.toEmbedding
    have hyR : y ∈ setY cR 0 := by rw [setY_comp_cycleFiveReflect]; exact hy
    have huR : u ∈ setB cR 4 := by rw [setB_comp_cycleFiveReflect]; exact huB0
    have hwR : w ∈ setA cR 2 ∪ setA cR 3 := by
      rw [setA_comp_cycleFiveReflect, setA_comp_cycleFiveReflect]
      exact hw.symm
    exact half cR y hyR u (.inr huR) w hwR
  · exact half c y hy u (.inr huB4) w hw

/-- Completeness relations between `B_{i-1}` (respectively `B_i`) and `X_{i+1} ∪ Z_i` / `Z_{i+2}`
(respectively `X_{i-1} ∪ Z_i` / `Z_{i-2}`) around any induced `C₅` in a `(P₂ + P₃, gem)`-free
graph. -/
theorem claim_F1_setB_complete (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (setB c (i - 1)) (setX c (i + 1) ∪ setZ c i) ∧
      ((setX c (i + 1) ∪ setZ c i).Nonempty →
        AreComplete G (setB c (i - 1)) (setZ c (i + 2))) ∧
      AreComplete G (setB c i) (setX c (i - 1) ∪ setZ c i) ∧
      ((setX c (i - 1) ∪ setZ c i).Nonempty →
        AreComplete G (setB c i) (setZ c (i - 2))) := by
  have half : ∀ c' : cycleGraph 5 ↪g G,
      AreComplete G (setB c' 4) (setX c' 1 ∪ setZ c' 0) ∧
        ((setX c' 1 ∪ setZ c' 0).Nonempty → AreComplete G (setB c' 4) (setZ c' 2)) := by
    intro c'
    have hc1 : AreComplete G (setB c' 4) (setX c' 1 ∪ setZ c' 0) := by
      intro b hb z hz
      by_contra hnbz
      have hz2 : G.Adj z (c' 2) :=
        hz.elim (fun h ↦ (h.2 2).mpr (.inr rfl)) (fun h ↦ (h.2 2).mpr (.inr (.inr rfl)))
      have hnz1 : ¬ G.Adj z (c' 1) :=
        hz.elim (fun h ↦ mt (h.2 1).mp (by decide)) (fun h ↦ mt (h.2 1).mp (by decide))
      have hnz4 : ¬ G.Adj z (c' 4) :=
        hz.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
      have hz_out : z ∉ Set.range c' := hz.elim And.left And.left
      exact not_p2p3_f1m hG b (c' 4) z (c' 2) (c' 1)
        (fun h ↦ hz_out ⟨1, h.symm⟩) ((hb.2 4).mpr (.inl rfl))
        hz2 (cycleFive_adj_sub_one c' 2) hnz1
        hnbz (mt (hb.2 2).mp (by decide)) (mt (hb.2 1).mp (by decide))
        (fun h ↦ hnz4 h.symm) (mt c'.map_adj_iff.mp (by decide))
        (mt c'.map_adj_iff.mp (by decide))
    refine ⟨hc1, fun ⟨z', hz'⟩ b hb z hz ↦ ?_⟩
    by_contra hnbz
    have hzb : z ≠ b := fun h ↦ mt (hb.2 2).mp (by decide) (h ▸ (hz.2 2).mpr (.inr (.inl rfl)))
    have hnzz' : ¬ G.Adj z z' := by
      rcases hz' with hz'X | hz'Z
      · exact lem_YZ_M6_anticomplete hG c' 2 hz (.inr hz'X)
      · exact lem_YZ_M6_anticomplete hG c' 2 hz (.inl (.inl
          ⟨mem_unionZ.mpr ⟨0, hz'Z⟩,
            Set.disjoint_left.mp (disjoint_setZ (by decide : (0 : Fin 5) ≠ 2)) hz'Z⟩))
    have hzz'_ne : z ≠ z' := fun h ↦ by
      rcases hz' with hz'X | hz'Z
      · exact mt (hz'X.2 4).mp (by decide) (h ▸ (hz.2 4).mpr (.inr (.inr rfl)))
      · exact mt (hz'Z.2 4).mp (by decide) (h ▸ (hz.2 4).mpr (.inr (.inr rfl)))
    have hz'0 : G.Adj z' (c' 0) :=
      hz'.elim (fun h ↦ (h.2 0).mpr (.inl rfl)) (fun h ↦ (h.2 0).mpr (.inr (.inl rfl)))
    have hnz'4 : ¬ G.Adj z' (c' 4) :=
      hz'.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
    have hz'_out : z' ∉ Set.range c' := hz'.elim And.left And.left
    exact not_gem_f1m hG (c' 0) z (c' 4) b z'
      hzb hzz'_ne (fun h ↦ hz'_out ⟨4, h⟩)
      ((hz.2 0).mpr (.inl rfl)).symm (cycleFive_adj_sub_one c' 0)
      ((hb.2 0).mpr (.inr rfl)).symm hz'0.symm
      ((hz.2 4).mpr (.inr (.inr rfl))) ((hb.2 4).mpr (.inl rfl)).symm (hc1 hb hz')
      (fun h ↦ hnbz h.symm) hnzz' (fun h ↦ hnz'4 h.symm)
  let cRot := c.comp (cycleFiveRotate i).toEmbedding
  have hA := half cRot
  simp only [cRot, setB_comp_cycleFiveRotate, setX_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
    fin5_zero_add_f1m, fin5_one_add_f1m, fin5_two_add_f1m, fin5_four_add_f1m] at hA
  let cRef := cRot.comp cycleFiveReflect.toEmbedding
  have hB := half cRef
  simp only [cRef, cRot, setB_comp_cycleFiveReflect, setX_comp_cycleFiveReflect,
    setZ_comp_cycleFiveReflect, setB_comp_cycleFiveRotate, setX_comp_cycleFiveRotate,
    setZ_comp_cycleFiveRotate, show -(4 : Fin 5) - 1 = 0 by decide,
    show -(1 : Fin 5) = 4 by decide, show -(0 : Fin 5) = 0 by decide,
    show -(2 : Fin 5) = 3 by decide, fin5_zero_add_f1m, fin5_three_add_f1m,
    fin5_four_add_f1m] at hB
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

end ClaimsOneToThree

/-! ### 3. Auxiliary Sets `S₁, S₂`, Perfection Bounds, and Claim 4 -/

section ClaimFour

variable {V : Type*} {G : SimpleGraph V}

/-- The auxiliary subset `S₁ := A₂ ∪ A₅ ∪ X₁` around an induced `C₅` (`Fin 5`-indexed as
`setA c 1 ∪ setA c 4 ∪ setX c 0`). -/
def f1SetS1 (c : cycleGraph 5 ↪g G) : Set V :=
  setA c 1 ∪ setA c 4 ∪ setX c 0

lemma f1SetS1_def (c : cycleGraph 5 ↪g G) :
    f1SetS1 c = setA c 1 ∪ setA c 4 ∪ setX c 0 := rfl

@[simp, grind =]
lemma mem_f1SetS1 {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ f1SetS1 c ↔ u ∈ setA c 1 ∨ u ∈ setA c 4 ∨ u ∈ setX c 0 := by
  simp only [f1SetS1_def, Set.mem_union]
  tauto

@[simp]
lemma f1SetS1_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    f1SetS1 (c.comp cycleFiveReflect.toEmbedding) = f1SetS1 c := by
  ext u
  simp only [mem_f1SetS1, setA_comp_cycleFiveReflect, setX_comp_cycleFiveReflect]
  change (u ∈ setA c 4 ∨ u ∈ setA c 1 ∨ u ∈ setX c 0) ↔ _
  tauto

/-- The auxiliary subset `S₂ := X₂ ∪ X₅ ∪ Z₁ ∪ Z₃ ∪ Z₄` around an induced `C₅` (`Fin 5`-indexed as
`setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3`). -/
def f1SetS2 (c : cycleGraph 5 ↪g G) : Set V :=
  setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3

lemma f1SetS2_def (c : cycleGraph 5 ↪g G) :
    f1SetS2 c = setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3 := rfl

@[simp, grind =]
lemma mem_f1SetS2 {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ f1SetS2 c ↔
      u ∈ setX c 1 ∨ u ∈ setX c 4 ∨ u ∈ setZ c 0 ∨ u ∈ setZ c 2 ∨ u ∈ setZ c 3 := by
  simp only [f1SetS2_def, Set.mem_union]
  tauto

@[simp]
lemma f1SetS2_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    f1SetS2 (c.comp cycleFiveReflect.toEmbedding) = f1SetS2 c := by
  ext u
  simp only [mem_f1SetS2, setX_comp_cycleFiveReflect, setZ_comp_cycleFiveReflect]
  change (u ∈ setX c 4 ∨ u ∈ setX c 1 ∨ u ∈ setZ c 0 ∨ u ∈ setZ c 3 ∨ u ∈ setZ c 2) ↔ _
  tauto

private lemma areAnticomplete_f1SetS1_setY_zero (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (f1SetS1 c) (setY c 0) :=
  fun _ hu _ hv ↦ ato_O1 hG c 0 (show _ ∈ setA c (0 + 1) ∪ setA c (0 - 1) ∪ setX c 0 from hu)
    (.inr hv)

private lemma areAnticomplete_f1SetS1_setR_zero (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (f1SetS1 c) (setR c 0) := by
  rw [setR_def, areAnticomplete_union_right]
  refine ⟨areAnticomplete_f1SetS1_setY_zero hG c,
    areAnticomplete_singleton_right.mpr fun u hu ↦ ?_⟩
  rcases mem_f1SetS1.mp hu with h | h | h <;> exact mt (h.2 0).mp (by decide)

private lemma areAnticomplete_f1SetS1_c23 (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (f1SetS1 c) {c 2, c 3} := by
  rintro u hu _ (rfl | rfl)
  · rcases mem_f1SetS1.mp hu with h | h | h <;> exact mt (h.2 2).mp (by decide)
  · rcases mem_f1SetS1.mp hu with h | h | h <;> exact mt (h.2 3).mp (by decide)

private lemma areAnticomplete_setR_zero_c23 (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (setR c 0) {c 2, c 3} := by
  rintro u (hu | rfl) _ (rfl | rfl)
  exacts [mt (hu.2 2).mp (by decide), mt (hu.2 3).mp (by decide),
    mt c.map_adj_iff.mp (by decide), mt c.map_adj_iff.mp (by decide)]

private lemma f1SetS2_subset_neighborSet_zero (c : cycleGraph 5 ↪g G) :
    f1SetS2 c ⊆ G.neighborSet (c 0) := by
  intro u hu
  rcases mem_f1SetS2.mp hu with h | h | h | h | h
  · exact ((h.2 0).mpr (.inl rfl)).symm
  · exact ((h.2 0).mpr (.inr rfl)).symm
  · exact ((h.2 0).mpr (.inr (.inl rfl))).symm
  · exact ((h.2 0).mpr (.inl rfl)).symm
  · exact ((h.2 0).mpr (.inr (.inr rfl))).symm

private lemma chromaticNumber_induce_f1SetS2_eq_cliqueNum [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    (G.induce (f1SetS2 c)).chromaticNumber = (G.induce (f1SetS2 c)).cliqueNum :=
  (isCograph_induce_of_subset_neighborSet hG.2
    (f1SetS2_subset_neighborSet_zero c)).chromaticNumber_eq_cliqueNum

private lemma isInducedSubgraphFree_pathThree_induce_f1SetS1 (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) :
    (G.induce (f1SetS1 c)).IsInducedSubgraphFree (pathGraph 3) := by
  obtain ⟨y, hy⟩ := hY0
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let p := (f 0).1; let q := (f 1).1; let r := (f 2).1
  have hpr : p ≠ r := fun h ↦ absurd (f.injective (Subtype.ext h)) (by decide)
  have hpq : G.Adj p q := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
  have hqr : G.Adj q r := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
  have hnpr : ¬ G.Adj p r :=
    mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
  have hn_y : ∀ u ∈ f1SetS1 c, ¬ G.Adj y u := fun u hu h ↦
    areAnticomplete_f1SetS1_setY_zero hG c hu hy h.symm
  have hn_0 : ∀ u ∈ f1SetS1 c, ¬ G.Adj (c 0) u := fun u hu h ↦
    areAnticomplete_f1SetS1_setR_zero hG c hu (.inr rfl) h.symm
  exact not_p2p3_f1m hG y (c 0) p q r hpr
    ((hy.2 0).mpr (.inr (.inl rfl))) hpq hqr hnpr
    (hn_y p (f 0).2) (hn_y q (f 1).2) (hn_y r (f 2).2)
    (hn_0 p (f 0).2) (hn_0 q (f 1).2) (hn_0 r (f 2).2)

private lemma chromaticNumber_induce_f1SetS1_setR_le [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) :
    (G.induce (f1SetS1 c ∪ setR c 0 ∪ {c 2, c 3})).chromaticNumber ≤
      ((max (G.induce (f1SetS1 c)).cliqueNum (G.induce (setR c 0)).cliqueNum : ℕ) : ℕ∞) := by
  obtain ⟨y₀, hy₀⟩ := hY0
  have hR0_ge2 : 2 ≤ (G.induce (setR c 0)).cliqueNum :=
    two_le_cliqueNum_induce_of_adj_f1m (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))
  refine (chromaticNumber_induce_three_le_max_f1m
    (areAnticomplete_f1SetS1_setR_zero hG c) (areAnticomplete_f1SetS1_c23 c)
    (areAnticomplete_setR_zero_c23 c)).trans (max_le (max_le ?_ ?_) ?_)
  · rw [chromaticNumber_eq_cliqueNum_of_pathGraph_three_free
      (isInducedSubgraphFree_pathThree_induce_f1SetS1 hG c ⟨y₀, hy₀⟩)]
    exact Nat.cast_le.mpr (le_max_left _ _)
  · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m (isClique_setR hG c 0)]
    exact Nat.cast_le.mpr (le_max_right _ _)
  · rw [chromaticNumber_induce_c23 c]
    exact Nat.cast_le.mpr (hR0_ge2.trans (le_max_right _ _))

private lemma areComplete_clique_f1SetS2_setY_zero (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    {K : Set V} (hK_sub : K ⊆ f1SetS2 c) (hK_clq : G.IsClique K) (hK2 : 2 ≤ K.ncard) :
    AreComplete G K (setY c 0) := by
  have mem_X14_of_not_adj : ∀ u ∈ K, ∀ y ∈ setY c 0, ¬ G.Adj u y →
      u ∈ setX c 1 ∪ setX c 4 := by
    intro u hu y hy hnuy
    obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < K.ncard) u
    have huv : G.Adj u v := hK_clq hu hv hvu.symm
    rcases mem_f1SetS2.mp (hK_sub hu) with huX1 | huX4 | huZ0 | huZ2 | huZ3
    · exact .inl huX1
    · exact .inr huX4
    · have hvZ0 : v ∈ setZ c 0 := by
        rcases mem_f1SetS2.mp (hK_sub hv) with hvX1 | hvX4 | hvZ0 | hvZ2 | hvZ3
        · exact (lem_YZ_M6_anticomplete hG c 0 huZ0 (.inl (.inr hvX1)) huv).elim
        · exact (lem_YZ_M6_anticomplete hG c 0 huZ0 (.inr hvX4) huv).elim
        · exact hvZ0
        · exact (lem_YZ_M6_anticomplete hG c 0 huZ0 (.inl (.inl
            ⟨mem_unionZ.mpr ⟨2, hvZ2⟩,
              Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hvZ2⟩)) huv).elim
        · exact (lem_YZ_M6_anticomplete hG c 0 huZ0 (.inl (.inl
            ⟨mem_unionZ.mpr ⟨3, hvZ3⟩,
              Set.disjoint_left.mp (disjoint_setZ (by decide : (3 : Fin 5) ≠ 0)) hvZ3⟩)) huv).elim
      exact (hnuy ((lem_YZ_M7_bigVerts hG c 0).1 ⟨huZ0, v, hvZ0, huv⟩ hy)).elim
    · exact (hnuy ((lem_YZ_M3 hG c 0).2 hy (.inl (.inr huZ2))).symm).elim
    · exact (hnuy ((lem_YZ_M3 hG c 0).2 hy (.inr huZ3)).symm).elim
  intro a ha y hy
  by_contra hnay
  have haX := mem_X14_of_not_adj a ha y hy hnay
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < K.ncard) a
  have hab : G.Adj a b := hK_clq ha hb hba.symm
  have ha0 : G.Adj a (c 0) := (f1SetS2_subset_neighborSet_zero c (hK_sub ha)).symm
  have hb0 : G.Adj b (c 0) := (f1SetS2_subset_neighborSet_zero c (hK_sub hb)).symm
  have ha_out : a ∉ Set.range c := haX.elim And.left And.left
  have hb_out : b ∉ Set.range c := by
    rcases mem_f1SetS2.mp (hK_sub hb) with h | h | h | h | h <;> exact h.1
  have hna1 : ¬ G.Adj a (c 1) :=
    haX.elim (fun h ↦ mt (h.2 1).mp (by decide)) (fun h ↦ mt (h.2 1).mp (by decide))
  have hna4 : ¬ G.Adj a (c 4) :=
    haX.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
  have hay_ne : a ≠ y := fun h ↦ hna1 (h ▸ (hy.2 1).mpr (.inr (.inr rfl)))
  have hnby : ¬ G.Adj b y := by
    intro hby
    have hb_n14 : ¬ G.Adj b (c 1) ∨ ¬ G.Adj b (c 4) := by
      rcases mem_f1SetS2.mp (hK_sub hb) with h | h | h | h | h
      · exact .inl (mt (h.2 1).mp (by decide))
      · exact .inl (mt (h.2 1).mp (by decide))
      · exact .inl (mt (h.2 1).mp (by decide))
      · exact .inl (mt (h.2 1).mp (by decide))
      · exact .inr (mt (h.2 4).mp (by decide))
    rcases hb_n14 with hnb1 | hnb4
    · exact not_gem_f1m hG (c 0) a b y (c 1)
        hay_ne (fun h ↦ ha_out ⟨1, h.symm⟩) (fun h ↦ hb_out ⟨1, h.symm⟩)
        ha0.symm hb0.symm ((hy.2 0).mpr (.inr (.inl rfl))).symm (cycleFive_adj_add_one c 0)
        hab hby ((hy.2 1).mpr (.inr (.inr rfl))) hnay hna1 hnb1
    · exact not_gem_f1m hG (c 0) a b y (c 4)
        hay_ne (fun h ↦ ha_out ⟨4, h.symm⟩) (fun h ↦ hb_out ⟨4, h.symm⟩)
        ha0.symm hb0.symm ((hy.2 0).mpr (.inr (.inl rfl))).symm (cycleFive_adj_sub_one c 0)
        hab hby ((hy.2 4).mpr (.inl rfl)) hnay hna4 hnb4
  have hbX := mem_X14_of_not_adj b hb y hy hnby
  have hnb1 : ¬ G.Adj b (c 1) :=
    hbX.elim (fun h ↦ mt (h.2 1).mp (by decide)) (fun h ↦ mt (h.2 1).mp (by decide))
  have hnb4 : ¬ G.Adj b (c 4) :=
    hbX.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
  exact not_p2p3_f1m hG a b (c 1) y (c 4)
    (c.injective.ne (by decide)) hab
    ((hy.2 1).mpr (.inr (.inr rfl))).symm ((hy.2 4).mpr (.inl rfl))
    (mt c.map_adj_iff.mp (by decide))
    hna1 hnay hna4 hnb1 hnby hnb4

private lemma areComplete_setA_one_setZ_zero_two (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreComplete G (setA c 1) (setZ c 0 ∪ setZ c 2) := by
  intro a ha z hz
  by_contra hnaz
  rcases hz with hz0 | hz2
  · exact not_p2p3_f1m hG a (c 1) z (c 3) (c 4)
      (fun h ↦ hz0.1 ⟨4, h.symm⟩) ((ha.2 1).mpr rfl)
      ((hz0.2 3).mpr (.inl rfl)) (cycleFive_adj_add_one c 3) (mt (hz0.2 4).mp (by decide))
      hnaz (mt (ha.2 3).mp (by decide)) (mt (ha.2 4).mp (by decide))
      (fun h ↦ mt (hz0.2 1).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide)) (mt c.map_adj_iff.mp (by decide))
  · exact not_p2p3_f1m hG a (c 1) z (c 4) (c 3)
      (fun h ↦ hz2.1 ⟨3, h.symm⟩) ((ha.2 1).mpr rfl)
      ((hz2.2 4).mpr (.inr (.inr rfl))) (cycleFive_adj_sub_one c 4) (mt (hz2.2 3).mp (by decide))
      hnaz (mt (ha.2 4).mp (by decide)) (mt (ha.2 3).mp (by decide))
      (fun h ↦ mt (hz2.2 1).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide)) (mt c.map_adj_iff.mp (by decide))

private lemma areComplete_clique_A1X0_f1SetS2 (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty)
    {Q Q' : Set V} (hQ_sub : Q ⊆ setA c 1 ∪ setX c 0) (hQ'_sub : Q' ⊆ f1SetS2 c)
    (hQ_clq : G.IsClique Q) (hQ'_clq : G.IsClique Q')
    (hQ3 : 3 ≤ Q.ncard) (hQ'2 : 2 ≤ Q'.ncard) :
    AreComplete G Q Q' := by
  obtain ⟨hindX1, hindX4⟩ := claim_F1_isIndepSet_setX hG hF1' c hY0
  have hindA1 : G.IsIndepSet (setA c 1) :=
    indep_sub_f1m (ato_O3 hG c 1) fun _ h ↦ .inl (.inl (.inl h))
  have hQX0_big : Q ∩ setX c 0 ⊆ bigVerts G (setX c 0) := by
    intro x ⟨hxQ, hxX0⟩
    have hdiff2 : 2 ≤ (Q \ {x}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hxQ]; omega
    obtain ⟨u₁, hu₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Q \ {x}).ncard ≠ 0)
    obtain ⟨u₂, hu₂, hu₂₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Q \ {x}).ncard) u₁
    have hex : ∃ w ∈ Q, w ≠ x ∧ w ∈ setX c 0 := by
      rcases hQ_sub hu₁.1 with hu₁A | hu₁X
      · rcases hQ_sub hu₂.1 with hu₂A | hu₂X
        · exact (hindA1 hu₁A hu₂A hu₂₁.symm (hQ_clq hu₁.1 hu₂.1 hu₂₁.symm)).elim
        · exact ⟨u₂, hu₂.1, hu₂.2, hu₂X⟩
      · exact ⟨u₁, hu₁.1, hu₁.2, hu₁X⟩
    obtain ⟨w, hwQ, hwx, hwX0⟩ := hex
    exact ⟨hxX0, w, hwX0, hQ_clq hxQ hwQ hwx.symm⟩
  have hQ_Z2 : AreComplete G Q (setZ c 2) := fun x hx z hz ↦
    (hQ_sub hx).elim (fun hxA ↦ areComplete_setA_one_setZ_zero_two hG c hxA (.inr hz))
      (fun hxX ↦ lem_YZ_M8_bigVerts hG c 0 (hQX0_big ⟨hx, hxX⟩) (.inl hz))
  have hQ_Z3 : AreComplete G Q (setZ c 3) := by
    intro x hx z hz
    rcases hQ_sub hx with hxA | hxX
    · by_contra hnxz
      obtain ⟨x', hx', hx'x⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < Q.ncard) x
      have hxx' : G.Adj x x' := hQ_clq hx hx' hx'x.symm
      have hx'X : x' ∈ setX c 0 :=
        (hQ_sub hx').resolve_left fun hx'A ↦ hindA1 hxA hx'A hx'x.symm hxx'
      have hx'z : G.Adj x' z := lem_YZ_M8_bigVerts hG c 0 (hQX0_big ⟨hx', hx'X⟩) (.inr hz)
      have hxz_ne : x ≠ z := fun h ↦ mt (hxA.2 0).mp (by decide)
        (h ▸ (hz.2 0).mpr (.inr (.inr rfl)))
      exact not_gem_f1m hG (c 1) x x' z (c 0)
        hxz_ne (fun h ↦ hxA.1 ⟨0, h.symm⟩) (fun h ↦ hx'X.1 ⟨0, h.symm⟩)
        ((hxA.2 1).mpr rfl).symm ((hx'X.2 1).mpr (.inr rfl)).symm
        ((hz.2 1).mpr (.inl rfl)).symm (cycleFive_adj_sub_one c 1)
        hxx' hx'z ((hz.2 0).mpr (.inr (.inr rfl)))
        hnxz (mt (hxA.2 0).mp (by decide)) (mt (hx'X.2 0).mp (by decide))
    · exact lem_YZ_M8_bigVerts hG c 0 (hQX0_big ⟨hx, hxX⟩) (.inr hz)
  have miss_le_one : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ∀ w ∈ f1SetS2 c, ¬ G.Adj u w → G.Adj v w := by
    intro u hu v hv huv w hw hnuw
    by_contra hnvw
    have huv_adj : G.Adj u v := hQ_clq hu hv huv
    have hn_u : ∀ j : Fin 5, j = 0 ∨ j = 2 ∨ j = 3 → ¬ G.Adj u (c j) := fun j hj ↦ by
      rcases hQ_sub hu with h | h <;> rcases hj with rfl | rfl | rfl <;>
        exact mt (h.2 _).mp (by decide)
    have hn_v : ∀ j : Fin 5, j = 0 ∨ j = 2 ∨ j = 3 → ¬ G.Adj v (c j) := fun j hj ↦ by
      rcases hQ_sub hv with h | h <;> rcases hj with rfl | rfl | rfl <;>
        exact mt (h.2 _).mp (by decide)
    rcases mem_f1SetS2.mp hw with hwX1 | hwX4 | hwZ0 | hwZ2 | hwZ3
    · exact not_p2p3_f1m hG u v (c 0) w (c 2)
        (c.injective.ne (by decide)) huv_adj
        ((hwX1.2 0).mpr (.inl rfl)).symm ((hwX1.2 2).mpr (.inr rfl))
        (mt c.map_adj_iff.mp (by decide))
        (hn_u 0 (.inl rfl)) hnuw (hn_u 2 (.inr (.inl rfl)))
        (hn_v 0 (.inl rfl)) hnvw (hn_v 2 (.inr (.inl rfl)))
    · exact not_p2p3_f1m hG u v (c 0) w (c 3)
        (c.injective.ne (by decide)) huv_adj
        ((hwX4.2 0).mpr (.inr rfl)).symm ((hwX4.2 3).mpr (.inl rfl))
        (mt c.map_adj_iff.mp (by decide))
        (hn_u 0 (.inl rfl)) hnuw (hn_u 3 (.inr (.inr rfl)))
        (hn_v 0 (.inl rfl)) hnvw (hn_v 3 (.inr (.inr rfl)))
    · exact not_p2p3_f1m hG u v (c 0) w (c 2)
        (c.injective.ne (by decide)) huv_adj
        ((hwZ0.2 0).mpr (.inr (.inl rfl))).symm ((hwZ0.2 2).mpr (.inr (.inr rfl)))
        (mt c.map_adj_iff.mp (by decide))
        (hn_u 0 (.inl rfl)) hnuw (hn_u 2 (.inr (.inl rfl)))
        (hn_v 0 (.inl rfl)) hnvw (hn_v 2 (.inr (.inl rfl)))
    · exact hnuw (hQ_Z2 hu hwZ2)
    · exact hnuw (hQ_Z3 hu hwZ3)
  intro x₁ hx₁ z₁ hz₁
  by_contra hnx₁z₁
  have hdiff2 : 2 ≤ (Q \ {x₁}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hx₁]; omega
  obtain ⟨x₂, hx₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Q \ {x₁}).ncard ≠ 0)
  obtain ⟨x₃, hx₃, hx₃₂⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Q \ {x₁}).ncard) x₂
  obtain ⟨z₂, hz₂, hz₂₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < Q'.ncard) z₁
  have hz₁₂ : G.Adj z₁ z₂ := hQ'_clq hz₁ hz₂ hz₂₁.symm
  have hx₂z₁ : G.Adj x₂ z₁ := miss_le_one x₁ hx₁ x₂ hx₂.1 (Ne.symm hx₂.2) z₁ (hQ'_sub hz₁) hnx₁z₁
  have hx₃z₁ : G.Adj x₃ z₁ := miss_le_one x₁ hx₁ x₃ hx₃.1 (Ne.symm hx₃.2) z₁ (hQ'_sub hz₁) hnx₁z₁
  have hex_x : ∃ x ∈ Q \ {x₁}, G.Adj x z₁ ∧ G.Adj x z₂ := by
    by_cases hx₂z₂ : G.Adj x₂ z₂
    · exact ⟨x₂, hx₂, hx₂z₁, hx₂z₂⟩
    · exact ⟨x₃, hx₃, hx₃z₁,
        miss_le_one x₂ hx₂.1 x₃ hx₃.1 hx₃₂.symm z₂ (hQ'_sub hz₂) hx₂z₂⟩
  obtain ⟨x, hx, hxz₁, hxz₂⟩ := hex_x
  have hx₁x : G.Adj x₁ x := hQ_clq hx₁ hx.1 (Ne.symm hx.2)
  have hx₁_1 : G.Adj x₁ (c 1) :=
    (hQ_sub hx₁).elim (fun h ↦ (h.2 1).mpr rfl) (fun h ↦ (h.2 1).mpr (.inr rfl))
  have hx_1 : G.Adj x (c 1) :=
    (hQ_sub hx.1).elim (fun h ↦ (h.2 1).mpr rfl) (fun h ↦ (h.2 1).mpr (.inr rfl))
  have hx₁_out : x₁ ∉ Set.range c := (hQ_sub hx₁).elim And.left And.left
  have hz₁_cases : z₁ ∈ setX c 1 ∨ z₁ ∈ setX c 4 ∨ z₁ ∈ setZ c 0 := by
    rcases mem_f1SetS2.mp (hQ'_sub hz₁) with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (hnx₁z₁ (hQ_Z2 hx₁ h)).elim
    · exact (hnx₁z₁ (hQ_Z3 hx₁ h)).elim
  have hnz₁_1 : ¬ G.Adj z₁ (c 1) := by
    rcases hz₁_cases with h | h | h <;> exact mt (h.2 1).mp (by decide)
  have hz₁_out : z₁ ∉ Set.range c := by rcases hz₁_cases with h | h | h <;> exact h.1
  have hz₂_out : z₂ ∉ Set.range c := by
    rcases mem_f1SetS2.mp (hQ'_sub hz₂) with h | h | h | h | h <;> exact h.1
  have hx₁z₁_ne : z₁ ≠ x₁ := fun h ↦ by subst h; exact hnz₁_1 hx₁_1
  by_cases hz₂_1 : G.Adj z₂ (c 1)
  · have hz₂Z3 : z₂ ∈ setZ c 3 := by
      rcases mem_f1SetS2.mp (hQ'_sub hz₂) with h | h | h | h | h
      · exact absurd ((h.2 1).mp hz₂_1) (by decide)
      · exact absurd ((h.2 1).mp hz₂_1) (by decide)
      · exact absurd ((h.2 1).mp hz₂_1) (by decide)
      · exact absurd ((h.2 1).mp hz₂_1) (by decide)
      · exact h
    have hz₁X1 : z₁ ∈ setX c 1 := by
      rcases hz₁_cases with h | h | h
      · exact h
      · exact (lem_YZ_M6_anticomplete hG c 3 hz₂Z3 (.inl (.inr h)) hz₁₂.symm).elim
      · exact (lem_YZ_M6_anticomplete hG c 3 hz₂Z3 (.inl (.inl
          ⟨mem_unionZ.mpr ⟨0, h⟩,
            Set.disjoint_left.mp (disjoint_setZ (by decide : (0 : Fin 5) ≠ 3)) h⟩))
          hz₁₂.symm).elim
    have hnx₁_0 : ¬ G.Adj x₁ (c 0) :=
      (hQ_sub hx₁).elim (fun h ↦ mt (h.2 0).mp (by decide)) (fun h ↦ mt (h.2 0).mp (by decide))
    exact not_gem_f1m hG z₂ z₁ (c 0) (c 1) x₁
      (fun h ↦ hz₁_out ⟨1, h.symm⟩) hx₁z₁_ne (fun h ↦ hx₁_out ⟨0, h⟩)
      hz₁₂.symm ((hz₂Z3.2 0).mpr (.inr (.inr rfl))) hz₂_1 (hQ_Z3 hx₁ hz₂Z3).symm
      ((hz₁X1.2 0).mpr (.inl rfl)) (cycleFive_adj_add_one c 0) hx₁_1.symm
      hnz₁_1 (fun h ↦ hnx₁z₁ h.symm) (fun h ↦ hnx₁_0 h.symm)
  · have hnx₁z₂ : ¬ G.Adj x₁ z₂ := fun hx₁z₂ ↦
      not_gem_f1m hG x z₁ z₂ x₁ (c 1)
        hx₁z₁_ne (fun h ↦ hz₁_out ⟨1, h.symm⟩) (fun h ↦ hz₂_out ⟨1, h.symm⟩)
        hxz₁ hxz₂ hx₁x.symm hx_1
        hz₁₂ hx₁z₂.symm hx₁_1
        (fun h ↦ hnx₁z₁ h.symm) hnz₁_1 hz₂_1
    have hz₂_cases : z₂ ∈ setX c 1 ∨ z₂ ∈ setX c 4 ∨ z₂ ∈ setZ c 0 := by
      rcases mem_f1SetS2.mp (hQ'_sub hz₂) with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact (hnx₁z₂ (hQ_Z2 hx₁ h)).elim
      · exact (hnx₁z₂ (hQ_Z3 hx₁ h)).elim
    have not_both_Z0 : ¬ (z₁ ∈ setZ c 0 ∧ z₂ ∈ setZ c 0) := by
      rintro ⟨hz₁0, hz₂0⟩
      have hx₁X0 : x₁ ∈ setX c 0 := (hQ_sub hx₁).resolve_left fun hx₁A ↦
        hnx₁z₁ (areComplete_setA_one_setZ_zero_two hG c hx₁A (.inl hz₁0))
      exact not_p2p3_f1m hG z₁ z₂ (c 1) x₁ (c 4)
        (c.injective.ne (by decide)) hz₁₂
        hx₁_1.symm ((hx₁X0.2 4).mpr (.inl rfl)) (mt c.map_adj_iff.mp (by decide))
        hnz₁_1 (fun h ↦ hnx₁z₁ h.symm) (mt (hz₁0.2 4).mp (by decide))
        hz₂_1 (fun h ↦ hnx₁z₂ h.symm) (mt (hz₂0.2 4).mp (by decide))
    have hz₁_X : z₁ ∈ setX c 1 ∨ z₁ ∈ setX c 4 := by
      rcases hz₁_cases with h | h | hz₁0
      · exact .inl h
      · exact .inr h
      · rcases hz₂_cases with hz₂X1 | hz₂X4 | hz₂0
        · exact (lem_YZ_M6_anticomplete hG c 0 hz₁0 (.inl (.inr hz₂X1)) hz₁₂).elim
        · exact (lem_YZ_M6_anticomplete hG c 0 hz₁0 (.inr hz₂X4) hz₁₂).elim
        · exact (not_both_Z0 ⟨hz₁0, hz₂0⟩).elim
    have hz₂_X : z₂ ∈ setX c 1 ∨ z₂ ∈ setX c 4 := by
      rcases hz₂_cases with h | h | hz₂0
      · exact .inl h
      · exact .inr h
      · rcases hz₁_X with hz₁X1 | hz₁X4
        · exact (lem_YZ_M6_anticomplete hG c 0 hz₂0 (.inl (.inr hz₁X1)) hz₁₂.symm).elim
        · exact (lem_YZ_M6_anticomplete hG c 0 hz₂0 (.inr hz₁X4) hz₁₂.symm).elim
    have p2p3_cross : ∀ u ∈ setX c 1, ∀ v ∈ setX c 4, G.Adj u v →
        ¬ G.Adj x₁ u → ¬ G.Adj x₁ v → False := fun u hu v hv huv hnu hnv ↦ by
      have hnx₁_3 : ¬ G.Adj x₁ (c 3) :=
        (hQ_sub hx₁).elim (fun h ↦ mt (h.2 3).mp (by decide)) (fun h ↦ mt (h.2 3).mp (by decide))
      exact not_p2p3_f1m hG x₁ (c 1) u v (c 3)
        (fun h ↦ hu.1 ⟨3, h.symm⟩) hx₁_1
        huv ((hv.2 3).mpr (.inl rfl)) (mt (hu.2 3).mp (by decide))
        hnu hnv hnx₁_3
        (fun h ↦ mt (hu.2 1).mp (by decide) h.symm)
        (fun h ↦ mt (hv.2 1).mp (by decide) h.symm)
        (mt c.map_adj_iff.mp (by decide))
    rcases hz₁_X with hz₁X1 | hz₁X4 <;> rcases hz₂_X with hz₂X1 | hz₂X4
    · exact hindX1 hz₁X1 hz₂X1 hz₂₁.symm hz₁₂
    · exact p2p3_cross z₁ hz₁X1 z₂ hz₂X4 hz₁₂ hnx₁z₁ hnx₁z₂
    · exact p2p3_cross z₂ hz₂X1 z₁ hz₁X4 hz₁₂.symm hnx₁z₂ hnx₁z₁
    · exact hindX4 hz₁X4 hz₂X4 hz₂₁.symm hz₁₂

private lemma clique_f1SetS1_subset (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    {Q : Set V} (hQ_sub : Q ⊆ f1SetS1 c) (hQ_clq : G.IsClique Q) (hQ3 : 3 ≤ Q.ncard) :
    Q ⊆ setA c 1 ∪ setX c 0 ∨ Q ⊆ setA c 4 ∪ setX c 0 := by
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨a₄, ha₄Q, ha₄_not⟩, ⟨a₁, ha₁Q, ha₁_not⟩⟩ := hnot
  have ha₄ : a₄ ∈ setA c 4 := by
    rcases mem_f1SetS1.mp (hQ_sub ha₄Q) with h | h | h
    · exact (ha₄_not (.inl h)).elim
    · exact h
    · exact (ha₄_not (.inr h)).elim
  have ha₁ : a₁ ∈ setA c 1 := by
    rcases mem_f1SetS1.mp (hQ_sub ha₁Q) with h | h | h
    · exact h
    · exact (ha₁_not (.inl h)).elim
    · exact (ha₁_not (.inr h)).elim
  have ha₄₁ : a₄ ≠ a₁ := fun h ↦
    Set.disjoint_left.mp (disjoint_setA (by decide : (4 : Fin 5) ≠ 1)) ha₄ (h ▸ ha₁)
  have hdiff2 : 2 ≤ (Q \ {a₁}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem ha₁Q]; omega
  obtain ⟨x, ⟨hxQ, hxa₁⟩, hxa₄⟩ :=
    Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Q \ {a₁}).ncard) a₄
  have hindA1 : G.IsIndepSet (setA c 1) :=
    indep_sub_f1m (ato_O3 hG c 1) fun _ h ↦ .inl (.inl (.inl h))
  have hindA4 : G.IsIndepSet (setA c 4) :=
    indep_sub_f1m (ato_O3 hG c 4) fun _ h ↦ .inl (.inl (.inl h))
  have hxX0 : x ∈ setX c 0 := by
    rcases mem_f1SetS1.mp (hQ_sub hxQ) with h | h | h
    · exact (hindA1 h ha₁ hxa₁ (hQ_clq hxQ ha₁Q hxa₁)).elim
    · exact (hindA4 h ha₄ hxa₄ (hQ_clq hxQ ha₄Q hxa₄)).elim
    · exact h
  exact not_gem_f1m hG x (c 1) a₁ a₄ (c 4)
    (fun h ↦ ha₄.1 ⟨1, h⟩) (c.injective.ne (by decide)) (fun h ↦ ha₁.1 ⟨4, h.symm⟩)
    ((hxX0.2 1).mpr (.inr rfl)) (hQ_clq hxQ ha₁Q hxa₁) (hQ_clq hxQ ha₄Q hxa₄)
    ((hxX0.2 4).mpr (.inl rfl))
    ((ha₁.2 1).mpr rfl).symm (hQ_clq ha₁Q ha₄Q ha₄₁.symm) ((ha₄.2 4).mpr rfl)
    (fun h ↦ mt (ha₄.2 1).mp (by decide) h.symm)
    (mt c.map_adj_iff.mp (by decide)) (mt (ha₁.2 4).mp (by decide))

private lemma clique_A1X0_add_f1SetS2_le [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty)
    {Q : Set V} (hQ_sub : Q ⊆ setA c 1 ∪ setX c 0) (hQ_clq : G.IsClique Q) (hQ3 : 3 ≤ Q.ncard) :
    Q.ncard + (G.induce (f1SetS2 c)).cliqueNum ≤ G.cliqueNum := by
  set q' := (G.induce (f1SetS2 c)).cliqueNum
  have hQ_ind : (G.induce Q).cliqueNum = Q.ncard := cliqueNum_induce_eq_ncard_of_isClique hQ_clq
  rcases (show q' = 0 ∨ q' = 1 ∨ 2 ≤ q' by omega) with hq'0 | hq'1 | hq'2
  · rw [hq'0, add_zero, ← hQ_ind]
    exact G.cliqueNum_induce_le Q
  · rw [hq'1]
    have hcomp : AreComplete G Q {c 1} := areComplete_singleton_right.mpr fun u hu ↦
      (hQ_sub hu).elim (fun h ↦ (h.2 1).mpr rfl) (fun h ↦ (h.2 1).mpr (.inr rfl))
    have hadd := cliqueNum_induce_add_le_cliqueNum hcomp
    rwa [hQ_ind, cliqueNum_induce_singleton_f1m (c 1)] at hadd
  · obtain ⟨Q', hQ'_sub, hQ'_clq, hQ'_card⟩ :=
      exists_isClique_ncard_eq_cliqueNum (G := G) (f1SetS2 c)
    have hcomp := areComplete_clique_A1X0_f1SetS2 hG hF1' c hY0 hQ_sub hQ'_sub hQ_clq hQ'_clq
      hQ3 (by omega)
    have hadd := cliqueNum_induce_add_le_cliqueNum hcomp
    rwa [hQ_ind, cliqueNum_induce_eq_ncard_of_isClique hQ'_clq, hQ'_card] at hadd

/-- In a finite `F₁'`-free `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, `G` contains a
clique of size `max(ω(G[f1SetS1 c]), ω(G[setR c 0])) + ω(G[f1SetS2 c])`. -/
theorem claim_F1_clique_bound [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    max (G.induce (f1SetS1 c)).cliqueNum (G.induce (setR c 0)).cliqueNum +
      (G.induce (f1SetS2 c)).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨y₀, hy₀⟩ := hY0
  have hR0_ge2 : 2 ≤ (G.induce (setR c 0)).cliqueNum :=
    two_le_cliqueNum_induce_of_adj_f1m (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))
  set q' := (G.induce (f1SetS2 c)).cliqueNum
  by_cases hS1_le : (G.induce (f1SetS1 c)).cliqueNum ≤ (G.induce (setR c 0)).cliqueNum
  · rw [max_eq_right hS1_le]
    rcases (show q' = 0 ∨ q' = 1 ∨ 2 ≤ q' by omega) with hq'0 | hq'1 | hq'2
    · rw [hq'0, add_zero]; exact G.cliqueNum_induce_le (setR c 0)
    · rw [hq'1]; exact cliqueNum_setR_zero_add_one_le c
    · obtain ⟨K, hK_sub, hK_clq, hK_card⟩ :=
        exists_isClique_ncard_eq_cliqueNum (G := G) (f1SetS2 c)
      have hcomp : AreComplete G (setR c 0) K := by
        rw [setR_def, areComplete_union_left]
        refine ⟨(areComplete_clique_f1SetS2_setY_zero hG c hK_sub hK_clq (by omega)).symm,
          areComplete_singleton_left.mpr fun u hu ↦ f1SetS2_subset_neighborSet_zero c (hK_sub hu)⟩
      have hadd := cliqueNum_induce_add_le_cliqueNum hcomp
      rwa [cliqueNum_induce_eq_ncard_of_isClique hK_clq, hK_card] at hadd
  · push Not at hS1_le
    rw [max_eq_left hS1_le.le]
    obtain ⟨Q, hQ_sub, hQ_clq, hQ_card⟩ :=
      exists_isClique_ncard_eq_cliqueNum (G := G) (f1SetS1 c)
    have hQ3 : 3 ≤ Q.ncard := by omega
    rw [← hQ_card]
    rcases clique_f1SetS1_subset hG c hQ_sub hQ_clq hQ3 with hsub1 | hsub4
    · exact clique_A1X0_add_f1SetS2_le hG hF1' c ⟨y₀, hy₀⟩ hsub1 hQ_clq hQ3
    · let cR := c.comp cycleFiveReflect.toEmbedding
      have hY0R : (setY cR 0).Nonempty := by rw [setY_comp_cycleFiveReflect]; exact ⟨y₀, hy₀⟩
      have hsubR : Q ⊆ setA cR 1 ∪ setX cR 0 := by
        rw [setA_comp_cycleFiveReflect, setX_comp_cycleFiveReflect]; exact hsub4
      have hR := clique_A1X0_add_f1SetS2_le hG hF1' cR hY0R hsubR hQ_clq hQ3
      rwa [f1SetS2_comp_cycleFiveReflect] at hR

end ClaimFour

/-! ### 4. Claims 5–6 and Theorem `\ref{thm:F1}` -/

section MainTheoremF1

variable {V : Type*} {G : SimpleGraph V}

private lemma isIndepSet_B2Tc1c4 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    G.IsIndepSet (setB c 2 ∪ setT c ∪ {c 1, c 4}) := by
  have hBT : G.IsIndepSet (setB c 2 ∪ setT c) :=
    indep_sub_f1m (ato_O3 hG c 2) fun _ h ↦ h.elim (fun h' ↦ .inl (.inr h')) .inr
  refine isIndepSet_union_of_areAnticomplete hBT
    (isIndepSet_pair_nonadj_f1m c (by decide : ¬ (cycleGraph 5).Adj 1 4)) ?_
  rintro u (hu | hu) _ (rfl | rfl)
  exacts [mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide), hu.2 1, hu.2 4]

private lemma chromaticNumber_le_of_setB_zero_nonempty [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) (hB0 : (setB c 0).Nonempty) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨b₁, hb₁⟩ := hB0
  obtain ⟨y₀, hy₀⟩ := hY0
  have hO4 := (ato_O4 hG c 0).resolve_left (Set.Nonempty.ne_empty ⟨b₁, hb₁⟩)
  have hB4 : setB c 4 = ∅ := Set.subset_empty_iff.mp (hO4 ▸ Set.subset_union_right)
  have hAB := (claim_F1_AB_empty hG c ⟨y₀, hy₀⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨b₁, .inl (.inr hb₁)⟩)
  have hA_emp : ∀ i : Fin 5, setA c i = ∅ := fun i ↦ by
    rcases eq_or_ne i 3 with rfl | hne3
    · exact Set.subset_empty_iff.mp (hAB ▸ Set.subset_union_right)
    · rw [Set.eq_empty_iff_forall_notMem]
      intro a ha
      exact Set.eq_empty_iff_forall_notMem.mp hO4 a
        (.inl (.inl ⟨mem_unionA.mpr ⟨i, ha⟩, Set.disjoint_left.mp (disjoint_setA hne3) ha⟩))
  have hZ2 : setZ c 2 = ∅ := (lem_YZ_M2 hG c 2).resolve_right fun h ↦
    (Set.Nonempty.ne_empty ⟨b₁, hb₁⟩)
      (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_right _) _))
  have hR0_ge2 : 2 ≤ (G.induce (setR c 0)).cliqueNum :=
    two_le_cliqueNum_induce_of_adj_f1m (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))
  have hanti_X0_R0 : AreAnticomplete G (setX c 0) (setR c 0) :=
    (areAnticomplete_f1SetS1_setR_zero hG c).mono_left fun _ h ↦ mem_f1SetS1.mpr (.inr (.inr h))
  have hanti_X0_c23 : AreAnticomplete G (setX c 0) {c 2, c 3} :=
    (areAnticomplete_f1SetS1_c23 c).mono_left fun _ h ↦ mem_f1SetS1.mpr (.inr (.inr h))
  have hanti_R0_c23 : AreAnticomplete G (setR c 0) {c 2, c 3} := areAnticomplete_setR_zero_c23 c
  by_cases hX0_gt : (G.induce (setR c 0)).cliqueNum < (G.induce (setX c 0)).cliqueNum
  · set q := max (G.induce (f1SetS1 c)).cliqueNum (G.induce (setR c 0)).cliqueNum
    set q' := (G.induce (f1SetS2 c)).cliqueNum
    have hX0_le_q : (G.induce (setX c 0)).cliqueNum ≤ q :=
      (cliqueNum_induce_mono_f1m (fun _ h ↦ mem_f1SetS1.mpr (.inr (.inr h)))).trans
        (le_max_left _ _)
    let U₁ := (setB c 0 ∪ setR c 0) ∪ setX c 0 ∪ {c 2, c 3}
    let U₂ := f1SetS2 c
    let U₃ := setB c 2 ∪ setT c ∪ {c 1, c 4}
    have hU1_le : (G.induce U₁).chromaticNumber ≤ (q : ℕ∞) := by
      have h12 : AreAnticomplete G (setB c 0 ∪ setR c 0) (setX c 0) :=
        areAnticomplete_union_left.mpr
          ⟨fun u hu v hv ↦ (ato_O1 hG c 0).symm (.inl (.inl (.inr hu))) (.inr hv),
           hanti_X0_R0.symm⟩
      have h13 : AreAnticomplete G (setB c 0 ∪ setR c 0) {c 2, c 3} :=
        areAnticomplete_union_left.mpr
          ⟨by rintro u hu _ (rfl | rfl) <;> exact mt (hu.2 _).mp (by decide), hanti_R0_c23⟩
      refine (chromaticNumber_induce_three_le_max_f1m h12 h13 hanti_X0_c23).trans
        (max_le (max_le ?_ ?_) ?_)
      · calc (G.induce (setB c 0 ∪ setR c 0)).chromaticNumber
            ≤ (G.induce (setB c 0)).chromaticNumber +
                (G.induce (setR c 0)).chromaticNumber := chromaticNumber_induce_union_le
          _ ≤ 1 + ((G.induce (setR c 0)).cliqueNum : ℕ∞) := by
              rw [chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m (isClique_setR hG c 0)]
              exact add_le_add
                (chromaticNumber_le_one_of_isIndepSet
                  (indep_sub_f1m (ato_O3 hG c 0) fun _ h ↦ .inl (.inr h)))
                le_rfl
          _ ≤ (q : ℕ∞) := by exact_mod_cast (show 1 + (G.induce (setR c 0)).cliqueNum ≤ q by omega)
      · rw [chromaticNumber_eq_cliqueNum_of_pathGraph_three_free (lem_per_L1 hG c 0).1]
        exact Nat.cast_le.mpr hX0_le_q
      · rw [chromaticNumber_induce_c23 c]
        exact_mod_cast (hR0_ge2.trans (le_max_right _ _))
    have hcov : (Set.univ : Set V) ⊆ U₁ ∪ U₂ ∪ U₃ := by
      intro v _
      have hm := mem_f1_reduced_parts hG hF1' hF1'' c ⟨y₀, hy₀⟩ v
      simp only [hA_emp, hB4, hZ2, Set.mem_empty_iff_false, false_or] at hm
      dsimp only [U₁, U₂, U₃]
      simp only [Set.mem_union, mem_setR, mem_f1SetS2, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hclq := claim_F1_clique_bound hG hF1' c ⟨y₀, hy₀⟩
    calc G.chromaticNumber
        ≤ (G.induce U₁).chromaticNumber + (G.induce U₂).chromaticNumber +
            (G.induce U₃).chromaticNumber := chromaticNumber_le_of_three_cover_f1m hcov
      _ ≤ (q : ℕ∞) + (q' : ℕ∞) + 1 := by
          rw [chromaticNumber_induce_f1SetS2_eq_cliqueNum hG c]
          exact add_le_add (add_le_add hU1_le le_rfl)
            (chromaticNumber_le_one_of_isIndepSet (isIndepSet_B2Tc1c4 hG c))
      _ ≤ (G.cliqueNum + 1 : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hclq 1
  · push Not at hX0_gt
    set r := (G.induce (setR c 0)).cliqueNum
    let W := setX c 4 ∪ setZ c 0 ∪ setZ c 3
    set w := (G.induce W).cliqueNum
    let C₁ := setB c 0 ∪ setX c 1
    let C₂ := setB c 2 ∪ setT c ∪ {c 1, c 4}
    let C₃ := setX c 0 ∪ setR c 0 ∪ {c 2, c 3}
    have hindC1 : G.IsIndepSet C₁ :=
      isIndepSet_union_of_areAnticomplete
        (indep_sub_f1m (ato_O3 hG c 0) fun _ h ↦ .inl (.inr h))
        (claim_F1_isIndepSet_setX hG hF1' c ⟨y₀, hy₀⟩).1
        (fun u hu v hv ↦ (ato_O1 hG c 1).symm (.inl (.inr hu)) (.inr hv))
    have hC3_le : (G.induce C₃).chromaticNumber ≤ (r : ℕ∞) := by
      refine (chromaticNumber_induce_three_le_max_f1m hanti_X0_R0 hanti_X0_c23 hanti_R0_c23).trans
        (max_le (max_le ?_ ?_) ?_)
      · rw [chromaticNumber_eq_cliqueNum_of_pathGraph_three_free (lem_per_L1 hG c 0).1]
        exact Nat.cast_le.mpr hX0_gt
      · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m (isClique_setR hG c 0)]
      · rw [chromaticNumber_induce_c23 c]; exact_mod_cast hR0_ge2
    have hW_chi : (G.induce W).chromaticNumber = (w : ℕ∞) := by
      have hsubW : W ⊆ G.neighborSet (c 0) := fun u hu ↦
        f1SetS2_subset_neighborSet_zero c (by
          rcases hu with (h | h) | h
          exacts [mem_f1SetS2.mpr (.inr (.inl h)), mem_f1SetS2.mpr (.inr (.inr (.inl h))),
            mem_f1SetS2.mpr (.inr (.inr (.inr (.inr h))))])
      exact (isCograph_induce_of_subset_neighborSet hG.2 hsubW).chromaticNumber_eq_cliqueNum
    have hcov : (Set.univ : Set V) ⊆ C₁ ∪ C₂ ∪ C₃ ∪ W := by
      intro v _
      have hm := mem_f1_reduced_parts hG hF1' hF1'' c ⟨y₀, hy₀⟩ v
      simp only [hA_emp, hB4, hZ2, Set.mem_empty_iff_false, false_or] at hm
      dsimp only [C₁, C₂, C₃, W]
      simp only [Set.mem_union, mem_setR, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hclq_wr : w + r + 1 ≤ G.cliqueNum := by
      by_cases hX4Z0 : (setX c 4 ∪ setZ c 0).Nonempty
      · have hY0_X4Z0 : AreComplete G (setY c 0) (setX c 4 ∪ setZ c 0) := by
          intro y hy z' hz'
          by_contra hnyz'
          have hz'b₁ : G.Adj z' b₁ := ((claim_F1_setB_complete hG c 0).2.2.1 hb₁ hz').symm
          have hb₁y : G.Adj b₁ y := ((lem_YZ_M3 hG c 0).2 hy (.inl (.inl (.inl (.inr hb₁))))).symm
          have hz'0 : G.Adj z' (c 0) :=
            hz'.elim (fun h ↦ (h.2 0).mpr (.inr rfl)) (fun h ↦ (h.2 0).mpr (.inr (.inl rfl)))
          have hnz'4 : ¬ G.Adj z' (c 4) :=
            hz'.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
          have hz'_out : z' ∉ Set.range c := hz'.elim And.left And.left
          have hz'y_ne : z' ≠ y := fun h ↦ hnz'4 (h ▸ (hy.2 4).mpr (.inl rfl))
          exact not_gem_f1m hG (c 0) z' b₁ y (c 4)
            hz'y_ne (fun h ↦ hz'_out ⟨4, h.symm⟩) (fun h ↦ hb₁.1 ⟨4, h.symm⟩)
            hz'0.symm ((hb₁.2 0).mpr (.inl rfl)).symm
            ((hy.2 0).mpr (.inr (.inl rfl))).symm (cycleFive_adj_sub_one c 0)
            hz'b₁ hb₁y ((hy.2 4).mpr (.inl rfl))
            (fun h ↦ hnyz' h.symm) hnz'4 (mt (hb₁.2 4).mp (by decide))
        have hcomp_R0_b1 : AreComplete G (setR c 0) {b₁} := by
          rw [areComplete_singleton_right]
          rintro u (hu | rfl)
          exacts [(lem_YZ_M3 hG c 0).2 hu (.inl (.inl (.inl (.inr hb₁)))),
            ((hb₁.2 0).mpr (.inl rfl)).symm]
        have hcomp_R0b1_W : AreComplete G (setR c 0 ∪ {b₁}) W := by
          obtain ⟨_, _, hcB1, hcB2⟩ := claim_F1_setB_complete hG c 0
          refine areComplete_union_left.mpr ⟨?_, areComplete_singleton_left.mpr fun u hu ↦ ?_⟩
          · rw [setR_def, areComplete_union_left]
            refine ⟨areComplete_union_right.mpr ⟨hY0_X4Z0,
                fun y hy z hz ↦ (lem_YZ_M3 hG c 0).2 hy (.inr hz)⟩,
              areComplete_singleton_left.mpr fun u hu ↦ ?_⟩
            rcases hu with (h | h) | h
            exacts [((h.2 0).mpr (.inr rfl)).symm, ((h.2 0).mpr (.inr (.inl rfl))).symm,
              ((h.2 0).mpr (.inr (.inr rfl))).symm]
          · exact hu.elim (fun h ↦ hcB1 hb₁ h) (fun h ↦ hcB2 hX4Z0 hb₁ h)
        have ha := cliqueNum_induce_add_le_of_areComplete hcomp_R0_b1
        rw [cliqueNum_induce_singleton_f1m b₁] at ha
        have hb := cliqueNum_induce_add_le_cliqueNum hcomp_R0b1_W
        dsimp only [r, w] at *; omega
      · rw [Set.not_nonempty_iff_eq_empty] at hX4Z0
        have hW_eq : W = setZ c 3 := by dsimp [W]; rw [hX4Z0, Set.empty_union]
        have hcomp_R0c1_Z3 : AreComplete G (setR c 0 ∪ {c 1}) (setZ c 3) := by
          refine areComplete_union_left.mpr ⟨?_,
            areComplete_singleton_left.mpr fun z hz ↦ ((hz.2 1).mpr (.inl rfl)).symm⟩
          rintro u (hu | rfl) z hz
          exacts [(lem_YZ_M3 hG c 0).2 hu (.inr hz), ((hz.2 0).mpr (.inr (.inr rfl))).symm]
        have ha := cliqueNum_induce_add_le_of_areComplete (areComplete_setR_zero_singleton_one c)
        rw [cliqueNum_induce_singleton_f1m (c 1)] at ha
        have hb := cliqueNum_induce_add_le_cliqueNum hcomp_R0c1_Z3
        have hw_eq : w = (G.induce (setZ c 3)).cliqueNum := by rw [← hW_eq]
        omega
    calc G.chromaticNumber
        ≤ (G.induce C₁).chromaticNumber + (G.induce C₂).chromaticNumber +
            (G.induce C₃).chromaticNumber + (G.induce W).chromaticNumber :=
          chromaticNumber_le_of_four_cover_f1m hcov
      _ ≤ 1 + 1 + (r : ℕ∞) + (w : ℕ∞) := by
          rw [hW_chi]
          exact add_le_add
            (add_le_add
              (add_le_add (chromaticNumber_le_one_of_isIndepSet hindC1)
                (chromaticNumber_le_one_of_isIndepSet (isIndepSet_B2Tc1c4 hG c)))
              hC3_le)
            le_rfl
      _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
          exact_mod_cast (show 1 + 1 + r + w ≤ G.cliqueNum + 1 by omega)

/-- In a finite `(F₁', F₁'')`-free `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, if
`setB c 0` or `setB c 4` is nonempty, then `χ(G) ≤ ω(G) + 1`. -/
theorem claim_F1_chromaticNumber_le_of_setB_zero_or_four [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty)
    (hB : (setB c 0).Nonempty ∨ (setB c 4).Nonempty) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  rcases hB with hB0 | hB4
  · exact chromaticNumber_le_of_setB_zero_nonempty hG hF1' hF1'' c hY0 hB0
  · let cR := c.comp cycleFiveReflect.toEmbedding
    exact chromaticNumber_le_of_setB_zero_nonempty hG hF1' hF1'' cR
      (by rw [setY_comp_cycleFiveReflect]; exact hY0)
      (by rw [setB_comp_cycleFiveReflect]; exact hB4)

private lemma chromaticNumber_le_of_A0_B2_Z3_empty [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty)
    (hA0 : (setA c 0).Nonempty) (hB2 : (setB c 2).Nonempty) (hZ3 : setZ c 3 = ∅) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨y₀, hy₀⟩ := hY0
  obtain ⟨a₀, ha₀⟩ := hA0
  obtain ⟨b₂, hb₂⟩ := hB2
  have hO4_2 := (ato_O4 hG c 2).resolve_left (Set.Nonempty.ne_empty ⟨b₂, hb₂⟩)
  have hA_other : ∀ i : Fin 5, i ≠ 0 → setA c i = ∅ := fun i hi ↦ by
    rw [Set.eq_empty_iff_forall_notMem]
    intro a ha
    exact Set.eq_empty_iff_forall_notMem.mp hO4_2 a
      (.inl (.inl ⟨mem_unionA.mpr ⟨i, ha⟩, Set.disjoint_left.mp (disjoint_setA hi) ha⟩))
  have hB0 : setB c 0 = ∅ := (ato_O4 hG c 0).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h a₀
      (.inl (.inl ⟨mem_unionA.mpr ⟨0, ha₀⟩,
        Set.disjoint_left.mp (disjoint_setA (by decide : (0 : Fin 5) ≠ 3)) ha₀⟩))
  have hB4 : setB c 4 = ∅ := (ato_O4 hG c 4).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h a₀
      (.inl (.inl ⟨mem_unionA.mpr ⟨0, ha₀⟩,
        Set.disjoint_left.mp (disjoint_setA (by decide : (0 : Fin 5) ≠ 2)) ha₀⟩))
  have hanti_Y0_B2 : AreAnticomplete G (setY c 0) (setB c 2) := by
    intro y hy b hb hadj
    have ha₀b : G.Adj a₀ b := ato_O2 hG c 3 (.inl ha₀) (.inl (.inl (.inr hb)))
    have hya₀ : G.Adj y a₀ := (lem_YZ_M3 hG c 0).2 hy (.inl (.inl (.inl (.inl (.inr ha₀)))))
    exact not_gem_f1m hG y b a₀ (c 0) (c 1)
      (fun h ↦ hb.1 ⟨0, h.symm⟩) (fun h ↦ hb.1 ⟨1, h.symm⟩) (fun h ↦ ha₀.1 ⟨1, h.symm⟩)
      hadj hya₀ ((hy.2 0).mpr (.inr (.inl rfl))) ((hy.2 1).mpr (.inr (.inr rfl)))
      ha₀b.symm ((ha₀.2 0).mpr rfl) (cycleFive_adj_add_one c 0)
      (mt (hb.2 0).mp (by decide)) (mt (hb.2 1).mp (by decide)) (mt (ha₀.2 1).mp (by decide))
  have hX0 : setX c 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    by_cases hxb₂ : G.Adj x b₂
    · exact not_p2p3_f1m hG y₀ (c 0) x b₂ (c 2)
        (fun h ↦ hx.1 ⟨2, h.symm⟩) ((hy₀.2 0).mpr (.inr (.inl rfl)))
        hxb₂ ((hb₂.2 2).mpr (.inl rfl)) (mt (hx.2 2).mp (by decide))
        (fun h ↦ areAnticomplete_f1SetS1_setY_zero hG c (mem_f1SetS1.mpr (.inr (.inr hx))) hy₀
          h.symm)
        (hanti_Y0_B2 hy₀ hb₂) (mt (hy₀.2 2).mp (by decide))
        (fun h ↦ mt (hx.2 0).mp (by decide) h.symm)
        (fun h ↦ mt (hb₂.2 0).mp (by decide) h.symm)
        (mt c.map_adj_iff.mp (by decide))
    · exact not_p2p3_f1m hG b₂ (c 2) x (c 4) (c 0)
        (fun h ↦ hx.1 ⟨0, h.symm⟩) ((hb₂.2 2).mpr (.inl rfl))
        ((hx.2 4).mpr (.inl rfl)) (cycleFive_adj_add_one c 4) (mt (hx.2 0).mp (by decide))
        (fun h ↦ hxb₂ h.symm) (mt (hb₂.2 4).mp (by decide)) (mt (hb₂.2 0).mp (by decide))
        (fun h ↦ mt (hx.2 2).mp (by decide) h.symm)
        (mt c.map_adj_iff.mp (by decide)) (mt c.map_adj_iff.mp (by decide))
  have hS1_emp : f1SetS1 c = ∅ := by
    rw [f1SetS1_def, hA_other 1 (by decide), hA_other 4 (by decide), hX0,
      Set.empty_union, Set.empty_union]
  set r := (G.induce (setR c 0)).cliqueNum
  set q' := (G.induce (f1SetS2 c)).cliqueNum
  have hr_ge2 : 2 ≤ r :=
    two_le_cliqueNum_induce_of_adj_f1m (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))
  let P₁ := setR c 0 ∪ (setB c 2 ∪ {c 3})
  let S₂' := setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2
  let P₂ := S₂' ∪ {c 1}
  let P₃ := setA c 0 ∪ setT c ∪ {c 2, c 4}
  have hP1_le : (G.induce P₁).chromaticNumber ≤ (r : ℕ∞) := by
    have hanti : AreAnticomplete G (setR c 0) (setB c 2 ∪ {c 3}) := by
      rintro u (hu | rfl) v (hv | rfl)
      exacts [hanti_Y0_B2 hu hv, mt (hu.2 3).mp (by decide),
        fun h ↦ mt (hv.2 0).mp (by decide) h.symm, mt c.map_adj_iff.mp (by decide)]
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hanti).trans (max_le ?_ ?_)
    · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique_f1m (isClique_setR hG c 0)]
    · calc (G.induce (setB c 2 ∪ {c 3})).chromaticNumber
          ≤ (G.induce (setB c 2)).chromaticNumber +
              (G.induce {c 3}).chromaticNumber := chromaticNumber_induce_union_le
        _ ≤ 1 + 1 := add_le_add
            (chromaticNumber_le_one_of_isIndepSet
              (indep_sub_f1m (ato_O3 hG c 2) fun _ h ↦ .inl (.inr h)))
            (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton (c 3)))
        _ ≤ (r : ℕ∞) := by exact_mod_cast hr_ge2
  have hP2_le : (G.induce P₂).chromaticNumber ≤ ((max q' 1 : ℕ) : ℕ∞) := by
    have hanti : AreAnticomplete G S₂' {c 1} := by
      rw [areAnticomplete_singleton_right]
      rintro u (((h | h) | h) | h) <;> exact mt (h.2 1).mp (by decide)
    have hS2'_sub : S₂' ⊆ f1SetS2 c := fun u hu ↦ by
      rcases hu with ((h | h) | h) | h
      exacts [mem_f1SetS2.mpr (.inl h), mem_f1SetS2.mpr (.inr (.inl h)),
        mem_f1SetS2.mpr (.inr (.inr (.inl h))), mem_f1SetS2.mpr (.inr (.inr (.inr (.inl h))))]
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hanti).trans (max_le ?_ ?_)
    · refine (chromaticNumber_induce_mono_f1m hS2'_sub).trans ?_
      rw [chromaticNumber_induce_f1SetS2_eq_cliqueNum hG c]
      exact Nat.cast_le.mpr (le_max_left q' 1)
    · exact (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton (c 1))).trans
        (by exact_mod_cast (le_max_right q' 1))
  have hindP3 : G.IsIndepSet P₃ := by
    have hAT : G.IsIndepSet (setA c 0 ∪ setT c) :=
      indep_sub_f1m (ato_O3 hG c 0) fun _ h ↦ h.elim (fun h' ↦ .inl (.inl (.inl h'))) .inr
    refine isIndepSet_union_of_areAnticomplete hAT
      (isIndepSet_pair_nonadj_f1m c (by decide : ¬ (cycleGraph 5).Adj 2 4)) ?_
    rintro u (hu | hu) _ (rfl | rfl)
    exacts [mt (hu.2 2).mp (by decide), mt (hu.2 4).mp (by decide), hu.2 2, hu.2 4]
  have hcov : (Set.univ : Set V) ⊆ P₁ ∪ P₂ ∪ P₃ := by
    intro v _
    have hm := mem_f1_reduced_parts hG hF1' hF1'' c ⟨y₀, hy₀⟩ v
    rw [hA_other 1 (by decide), hA_other 2 (by decide), hA_other 3 (by decide),
      hA_other 4 (by decide), hB0, hB4, hX0, hZ3] at hm
    simp only [Set.mem_empty_iff_false, false_or] at hm
    dsimp only [P₁, P₂, P₃, S₂']
    simp only [Set.mem_union, mem_setR, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hclq_max : r + max q' 1 ≤ G.cliqueNum := by
    have h4 := claim_F1_clique_bound hG hF1' c ⟨y₀, hy₀⟩
    rw [hS1_emp, cliqueNum_induce_empty_f1m, Nat.zero_max] at h4
    have h1 := cliqueNum_setR_zero_add_one_le c
    dsimp only [r, q'] at *; omega
  calc G.chromaticNumber
      ≤ (G.induce P₁).chromaticNumber + (G.induce P₂).chromaticNumber +
          (G.induce P₃).chromaticNumber := chromaticNumber_le_of_three_cover_f1m hcov
    _ ≤ (r : ℕ∞) + ((max q' 1 : ℕ) : ℕ∞) + 1 :=
        add_le_add (add_le_add hP1_le hP2_le) (chromaticNumber_le_one_of_isIndepSet hindP3)
    _ ≤ (G.cliqueNum + 1 : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hclq_max 1

/-- In a finite `(F₁', F₁'')`-free `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, if both
`setA c 0` and `setB c 2` are nonempty, then `χ(G) ≤ ω(G) + 1`. -/
theorem claim_F1_chromaticNumber_le_of_setA_zero_setB_two [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime)
    (hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty)
    (hA0 : (setA c 0).Nonempty) (hB2 : (setB c 2).Nonempty) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  have hZ23 : setZ c 2 = ∅ ∨ setZ c 3 = ∅ := by
    obtain ⟨b, hb⟩ := hB2
    by_contra hne
    push Not at hne
    obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := hne
    have hbz : G.Adj b z := (claim_F1_setB_complete hG c 2).2.2.1 hb (.inr hz)
    have hbz' : G.Adj b z' := (claim_F1_setB_complete hG c 3).1 hb (.inr hz')
    have hnzz' : ¬ G.Adj z z' := lem_YZ_M6_anticomplete hG c 2 hz
      (.inl (.inl ⟨mem_unionZ.mpr ⟨3, hz'⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (3 : Fin 5) ≠ 2)) hz'⟩))
    have hzz'_ne : z ≠ z' := fun h ↦
      Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 3)) hz (h ▸ hz')
    exact not_gem_f1m hG b z (c 2) (c 3) z'
      (fun h ↦ hz.1 ⟨3, h.symm⟩) hzz'_ne (fun h ↦ hz'.1 ⟨2, h⟩)
      hbz ((hb.2 2).mpr (.inl rfl)) ((hb.2 3).mpr (.inr rfl)) hbz'
      ((hz.2 2).mpr (.inr (.inl rfl))) (cycleFive_adj_add_one c 2)
      ((hz'.2 3).mpr (.inr (.inl rfl))).symm
      (mt (hz.2 3).mp (by decide)) hnzz' (fun h ↦ mt (hz'.2 2).mp (by decide) h.symm)
  rcases hZ23 with hZ2 | hZ3
  · let cR := c.comp cycleFiveReflect.toEmbedding
    exact chromaticNumber_le_of_A0_B2_Z3_empty hG hF1' hF1'' cR
      (by rw [setY_comp_cycleFiveReflect]; exact hY0)
      (by rw [setA_comp_cycleFiveReflect]; exact hA0)
      (by rw [setB_comp_cycleFiveReflect]; exact hB2)
      (by rw [setZ_comp_cycleFiveReflect]; exact hZ2)
  · exact chromaticNumber_le_of_A0_B2_Z3_empty hG hF1' hF1'' c hY0 hA0 hB2 hZ3

/-- Every finite `(P₂ + P₃, gem)`-free graph admitting an induced `F₁` embedding either belongs to
class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1_embedding [Finite V]
    (hG : IsP2P3GemFree G) (e : specialF1 ↪g G) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  by_cases hF1'_ex : Nonempty (specialF1Prime ↪g G)
  · exact inClassC_or_chromaticNumber_le_of_specialF1Prime hG hF1'_ex
  · by_cases hF1''_ex : Nonempty (specialF1DoublePrime ↪g G)
    · exact inClassC_or_chromaticNumber_le_of_specialF1DoublePrime hG hF1''_ex
    · right
      have hF1' : G.IsInducedSubgraphFree specialF1Prime :=
        (isInducedSubgraphFree_iff G specialF1Prime).mpr (not_nonempty_iff.mp hF1'_ex)
      have hF1'' : G.IsInducedSubgraphFree specialF1DoublePrime :=
        (isInducedSubgraphFree_iff G specialF1DoublePrime).mpr (not_nonempty_iff.mp hF1''_ex)
      obtain ⟨c, y₁, hne₁, hy₁4, hy₁0, hy₁1, hny₁2, hny₁3⟩ := exists_of_specialF1_embedding e
      have hY0 : (setY c 0).Nonempty :=
        ⟨y₁, mem_setY_zero_of_adj_f1m hne₁ hy₁4 hy₁0 hy₁1 hny₁2 hny₁3⟩
      by_cases hB04 : (setB c 0).Nonempty ∨ (setB c 4).Nonempty
      · exact claim_F1_chromaticNumber_le_of_setB_zero_or_four hG hF1' hF1'' c hY0 hB04
      · push Not at hB04
        obtain ⟨hB0, hB4⟩ := hB04
        by_cases hA0B2 : (setA c 0).Nonempty ∧ (setB c 2).Nonempty
        · exact claim_F1_chromaticNumber_le_of_setA_zero_setB_two hG hF1' hF1'' c hY0
            hA0B2.1 hA0B2.2
        · let M₁ := f1SetS1 c ∪ setR c 0 ∪ {c 2, c 3}
          let M₂ := f1SetS2 c
          let M₃ := setA c 0 ∪ setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 1, c 4}
          have hindM3 : G.IsIndepSet M₃ := by
            by_cases hA0 : (setA c 0).Nonempty
            · have hB2_emp : setB c 2 = ∅ :=
                Set.not_nonempty_iff_eq_empty.mp fun hB2 ↦ hA0B2 ⟨hA0, hB2⟩
              have hA23_emp : setA c 2 ∪ setA c 3 = ∅ :=
                (claim_F1_AB_empty hG c hY0).resolve_left
                  (Set.Nonempty.ne_empty (hA0.mono (Set.subset_union_of_subset_left
                    Set.subset_union_left _)))
              have hA2_emp : setA c 2 = ∅ :=
                Set.subset_empty_iff.mp (hA23_emp ▸ Set.subset_union_left)
              have hA3_emp : setA c 3 = ∅ :=
                Set.subset_empty_iff.mp (hA23_emp ▸ Set.subset_union_right)
              have hAT0 : G.IsIndepSet (setA c 0 ∪ setT c) :=
                indep_sub_f1m (ato_O3 hG c 0) fun _ h ↦
                  h.elim (fun h' ↦ .inl (.inl (.inl h'))) .inr
              have hind0 : G.IsIndepSet ((setA c 0 ∪ setT c) ∪ {c 1, c 4}) := by
                refine isIndepSet_union_of_areAnticomplete hAT0
                  (isIndepSet_pair_nonadj_f1m c (by decide : ¬ (cycleGraph 5).Adj 1 4)) ?_
                rintro u (hu | hu) _ (rfl | rfl)
                exacts [mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide), hu.2 1, hu.2 4]
              refine indep_sub_f1m hind0 ?_
              dsimp only [M₃]
              rw [hA2_emp, hA3_emp, hB2_emp]
              intro u hu
              simp only [Set.mem_union, Set.mem_empty_iff_false, or_false] at hu ⊢
              exact hu
            · have hA0_emp : setA c 0 = ∅ := Set.not_nonempty_iff_eq_empty.mp hA0
              have hind2 : G.IsIndepSet
                  ((setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c) ∪ {c 1, c 4}) := by
                refine isIndepSet_union_of_areAnticomplete (ato_O3 hG c 2)
                  (isIndepSet_pair_nonadj_f1m c (by decide : ¬ (cycleGraph 5).Adj 1 4)) ?_
                rintro u (((hu | hu) | hu) | hu) _ (rfl | rfl)
                exacts [mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
                  mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
                  mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
                  hu.2 1, hu.2 4]
              refine indep_sub_f1m hind2 ?_
              dsimp only [M₃]
              rw [hA0_emp]
              intro u hu
              simp only [Set.mem_union, Set.mem_empty_iff_false, false_or] at hu ⊢
              exact hu
          have hcov : (Set.univ : Set V) ⊆ M₁ ∪ M₂ ∪ M₃ := by
            intro v _
            have hm := mem_f1_reduced_parts hG hF1' hF1'' c hY0 v
            rw [hB0, hB4] at hm
            simp only [Set.mem_empty_iff_false, false_or] at hm
            dsimp only [M₁, M₂, M₃]
            simp only [Set.mem_union, mem_f1SetS1, mem_f1SetS2, mem_setR, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            tauto
          have hclq := claim_F1_clique_bound hG hF1' c hY0
          calc G.chromaticNumber
              ≤ (G.induce M₁).chromaticNumber + (G.induce M₂).chromaticNumber +
                  (G.induce M₃).chromaticNumber := chromaticNumber_le_of_three_cover_f1m hcov
            _ ≤ ((max (G.induce (f1SetS1 c)).cliqueNum
                    (G.induce (setR c 0)).cliqueNum : ℕ) : ℕ∞) +
                  ((G.induce (f1SetS2 c)).cliqueNum : ℕ∞) + 1 := by
                rw [chromaticNumber_induce_f1SetS2_eq_cliqueNum hG c]
                exact add_le_add
                  (add_le_add (chromaticNumber_induce_f1SetS1_setR_le hG c hY0) le_rfl)
                  (chromaticNumber_le_one_of_isIndepSet hindM3)
            _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
                exact_mod_cast Nat.add_le_add_right hclq 1

/-- Every finite `(P₂ + P₃, gem)`-free graph containing `F₁` as an induced subgraph either belongs
to class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1 [Finite V]
    (hG : IsP2P3GemFree G) (hF1 : Nonempty (specialF1 ↪g G)) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨e⟩ := hF1
  exact inClassC_or_chromaticNumber_le_of_specialF1_embedding hG e

end MainTheoremF1

end Papers.arxiv_2405_17819
