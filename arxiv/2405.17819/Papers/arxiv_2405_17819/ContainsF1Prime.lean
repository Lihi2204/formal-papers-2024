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

public import Papers.arxiv_2405_17819.CycleFiveBounds

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# `(P₂ + P₃, gem)`-Free Graphs Containing `F₁'` or `F₁''`

Chromatic and class-`\mathcal{C}` structure theorems for finite `(P₂ + P₃, gem)`-free graphs
containing an induced `F₁'` or `F₁''` from Arnab Char and T. Karthick, *An optimal chromatic bound
for ($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`, Section 4.1, lines 451–574).

## Main declarations

- **`F₁'` case**: `claim_F11_S_clique`,
  `claim_F11_clique_bound_of_setY3_empty`, `claim_F11_color_first`, `claim_F11_color_second`,
  `inClassC_or_chromaticNumber_le_of_specialF1Prime_embedding`,
  `inClassC_or_chromaticNumber_le_of_specialF1Prime`.
- **`F₁''` case**: `claim_F12_setY_empty`, `claim_F12_setA_empty`,
  `claim_F12_isIndepSet_setX_one`, `claim_F12_chromaticNumber_le_of_gt`, `claim_F12_clique_size`,
  `inClassC_or_chromaticNumber_le_of_specialF1DoublePrime_embedding`,
  `inClassC_or_chromaticNumber_le_of_specialF1DoublePrime`.

## Source correspondence

- **Section 4.1, Lemma `\ref{lem:F11}` (lines 455–515)**:
  `inClassC_or_chromaticNumber_le_of_specialF1Prime_embedding`,
  `inClassC_or_chromaticNumber_le_of_specialF1Prime`.
- **Section 4.1, Lemma `\ref{lem:F12}` (lines 519–573)**:
  `inClassC_or_chromaticNumber_le_of_specialF1DoublePrime_embedding`,
  `inClassC_or_chromaticNumber_le_of_specialF1DoublePrime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Induced Clique, Coloring, and Partition Helpers -/

section SharedHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma not_p2p3_f1 (hG : IsP2P3GemFree G)
    (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃) (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hG.1).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

private lemma not_gem_f1 (hG : IsP2P3GemFree G) (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

private lemma fin5_cases_f1 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma indep_sub_f1 {S T : Set V} (h : G.IsIndepSet T) (hST : S ⊆ T) : G.IsIndepSet S :=
  fun _ hu _ hv ↦ h (hST hu) (hST hv)

private lemma cliqueNum_induce_mono [Finite V] {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).cliqueNum ≤ (G.induce T).cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  let f : S ↪ T := ⟨fun x ↦ ⟨x.1, hST x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcl : (G.induce T).IsClique ((K.map f : Finset T) : Set T) := by
    intro x hx y hy hne
    simp only [Finset.coe_map, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hK.isClique ha hb fun h ↦ hne (congrArg f h)
  have hle := hcl.card_le_cliqueNum
  rwa [Finset.card_map, hK.card_eq] at hle

private lemma chromaticNumber_induce_mono {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).chromaticNumber ≤ (G.induce T).chromaticNumber := by
  by_cases hT : (G.induce T).chromaticNumber = ⊤
  · simp [hT]
  · have hom : G.induce S →g G.induce T := ⟨fun x ↦ ⟨x.1, hST x.2⟩, id⟩
    have hcT := (colorable_of_chromaticNumber_ne_top hT).of_hom hom
    have hle := hcT.chromaticNumber_le
    rwa [ENat.natCast_toNat hT] at hle

private lemma chromaticNumber_induce_eq_cliqueNum_of_isClique [Finite V] {S : Set V}
    (hS : G.IsClique S) :
    (G.induce S).chromaticNumber = (G.induce S).cliqueNum := by
  have hp3 : (G.induce S).IsInducedSubgraphFree (pathGraph 3) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hne : (f 0).1 ≠ (f 2).1 := fun h ↦
      absurd (f.injective (Subtype.ext h)) (by decide)
    have hnadj : ¬ G.Adj (f 0).1 (f 2).1 :=
      mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
    exact hnadj (hS (f 0).2 (f 2).2 hne)
  exact chromaticNumber_eq_cliqueNum_of_pathGraph_three_free hp3

private lemma cliqueNum_induce_empty : (G.induce (∅ : Set V)).cliqueNum = 0 := by
  obtain ⟨K, hK⟩ := (G.induce (∅ : Set V)).exists_isNClique_cliqueNum
  have hK_emp : K = ∅ := Finset.eq_empty_of_isEmpty K
  rw [← hK.card_eq, hK_emp, Finset.card_empty]

private lemma cliqueNum_induce_singleton (v : V) : (G.induce ({v} : Set V)).cliqueNum = 1 := by
  rw [cliqueNum_induce_eq_ncard_of_isClique (isClique_singleton v), Set.ncard_singleton]

private lemma cliqueNum_induce_pair_of_adj {u v : V} (hadj : G.Adj u v) :
    (G.induce ({u, v} : Set V)).cliqueNum = 2 := by
  have hcl : G.IsClique ({u, v} : Set V) := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    exacts [absurd rfl hne, hadj, hadj.symm, absurd rfl hne]
  rw [cliqueNum_induce_eq_ncard_of_isClique hcl, Set.ncard_pair hadj.ne]

private lemma two_le_cliqueNum_induce_of_adj [Finite V] {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    2 ≤ (G.induce S).cliqueNum := by
  have hsub : ({u, v} : Set V) ⊆ S := by rintro x (rfl | rfl) <;> assumption
  calc 2 = (G.induce ({u, v} : Set V)).cliqueNum := (cliqueNum_induce_pair_of_adj hadj).symm
    _ ≤ (G.induce S).cliqueNum := cliqueNum_induce_mono hsub

private lemma one_le_cliqueNum_induce_of_nonempty [Finite V] {S : Set V} (hS : S.Nonempty) :
    1 ≤ (G.induce S).cliqueNum := by
  obtain ⟨v, hv⟩ := hS
  have hsub : ({v} : Set V) ⊆ S := Set.singleton_subset_iff.mpr hv
  calc 1 = (G.induce ({v} : Set V)).cliqueNum := (cliqueNum_induce_singleton v).symm
    _ ≤ (G.induce S).cliqueNum := cliqueNum_induce_mono hsub

private lemma cliqueNum_induce_le_bigVerts_of_two_le [Finite V] {S : Set V}
    (h2 : 2 ≤ (G.induce S).cliqueNum) :
    (G.induce S).cliqueNum ≤ (G.induce (bigVerts G S)).cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  have hcard := hK.card_eq
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  have hmem : ∀ x ∈ K, x.1 ∈ bigVerts G S := fun x hx ↦ by
    rcases eq_or_ne x u₀ with rfl | hxu
    · exact ⟨x.2, v₀.1, v₀.2, hK.isClique hx hv₀ huv₀⟩
    · exact ⟨x.2, u₀.1, u₀.2, hK.isClique hx hu₀ hxu⟩
  let f : {x : S // x ∈ K} ↪ bigVerts G S :=
    ⟨fun x ↦ ⟨x.1.1, hmem x.1 x.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
  have hcl : (G.induce (bigVerts G S)).IsClique
      ((K.attach.map f : Finset (bigVerts G S)) : Set (bigVerts G S)) := by
    intro x hx y hy hne
    simp only [Finset.coe_map, Finset.coe_attach, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact hK.isClique a.2 b.2 fun h ↦ hne (congrArg f (Subtype.ext h))
  have hle := hcl.card_le_cliqueNum
  rwa [Finset.card_map, Finset.card_attach, hcard] at hle

private lemma areComplete_bigVerts_setZ_setR (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (bigVerts G (setZ c i)) (setR c i) := by
  rw [setR_def, areComplete_union_right]
  refine ⟨(lem_YZ_M7_bigVerts hG c i).1, areComplete_singleton_right.mpr fun z hz ↦ ?_⟩
  exact (hz.1.2 i).mpr (.inr (.inl rfl))

private lemma chromaticNumber_induce_three_le_max_of_areAnticomplete {S₁ S₂ S₃ : Set V}
    (h12 : AreAnticomplete G S₁ S₂) (h13 : AreAnticomplete G S₁ S₃)
    (h23 : AreAnticomplete G S₂ S₃) :
    (G.induce (S₁ ∪ S₂ ∪ S₃)).chromaticNumber ≤
      max (max (G.induce S₁).chromaticNumber (G.induce S₂).chromaticNumber)
        (G.induce S₃).chromaticNumber :=
  (chromaticNumber_induce_union_le_max_of_areAnticomplete
    (areAnticomplete_union_left.mpr ⟨h13, h23⟩)).trans
    (max_le_max_right _ (chromaticNumber_induce_union_le_max_of_areAnticomplete h12))

private lemma chromaticNumber_le_of_three_cover {S₁ S₂ S₃ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃) :
    G.chromaticNumber ≤
      (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
        (G.induce S₃).chromaticNumber :=
  (chromaticNumber_le_add_of_univ_subset hcov).trans
    (add_le_add chromaticNumber_induce_union_le le_rfl)

private lemma chromaticNumber_le_of_four_cover {S₁ S₂ S₃ S₄ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄) :
    G.chromaticNumber ≤
      (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
        (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber :=
  (chromaticNumber_le_add_of_univ_subset hcov).trans
    (add_le_add
      (chromaticNumber_induce_union_le.trans
        (add_le_add chromaticNumber_induce_union_le le_rfl))
      le_rfl)

private lemma chromaticNumber_le_of_five_cover {S₁ S₂ S₃ S₄ S₅ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅) :
    G.chromaticNumber ≤
      (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
        (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber +
        (G.induce S₅).chromaticNumber :=
  (chromaticNumber_le_add_of_univ_subset hcov).trans
    (add_le_add
      (chromaticNumber_induce_union_le.trans
        (add_le_add
          (chromaticNumber_induce_union_le.trans
            (add_le_add chromaticNumber_induce_union_le le_rfl))
          le_rfl))
      le_rfl)

private lemma mem_setY_zero_of_adj {c : cycleGraph 5 ↪g G} {y : V}
    (hne : ∀ i : Fin 5, y ≠ c i)
    (h4 : G.Adj y (c 4)) (h0 : G.Adj y (c 0)) (h1 : G.Adj y (c 1))
    (hn2 : ¬ G.Adj y (c 2)) (hn3 : ¬ G.Adj y (c 3)) :
    y ∈ setY c 0 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  fin_cases j
  exacts [iff_of_true h0 (by decide), iff_of_true h1 (by decide),
    iff_of_false hn2 (by decide), iff_of_false hn3 (by decide), iff_of_true h4 (by decide)]

private lemma mem_setY_one_of_adj {c : cycleGraph 5 ↪g G} {y : V}
    (hne : ∀ i : Fin 5, y ≠ c i)
    (h0 : G.Adj y (c 0)) (h1 : G.Adj y (c 1)) (h2 : G.Adj y (c 2))
    (hn3 : ¬ G.Adj y (c 3)) (hn4 : ¬ G.Adj y (c 4)) :
    y ∈ setY c 1 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  fin_cases j
  exacts [iff_of_true h0 (by decide), iff_of_true h1 (by decide),
    iff_of_true h2 (by decide), iff_of_false hn3 (by decide), iff_of_false hn4 (by decide)]

private lemma mem_setY_two_of_adj {c : cycleGraph 5 ↪g G} {y : V}
    (hne : ∀ i : Fin 5, y ≠ c i)
    (hn0 : ¬ G.Adj y (c 0)) (h1 : G.Adj y (c 1)) (h2 : G.Adj y (c 2))
    (h3 : G.Adj y (c 3)) (hn4 : ¬ G.Adj y (c 4)) :
    y ∈ setY c 2 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  fin_cases j
  exacts [iff_of_false hn0 (by decide), iff_of_true h1 (by decide),
    iff_of_true h2 (by decide), iff_of_true h3 (by decide), iff_of_false hn4 (by decide)]

private lemma isIndepSet_pair_nonadj (c : cycleGraph 5 ↪g G) {i j : Fin 5}
    (hn : ¬ (cycleGraph 5).Adj i j) :
    G.IsIndepSet ({c i, c j} : Set V) := by
  rintro u (rfl | rfl) v (rfl | rfl) hne
  exacts [absurd rfl hne, mt c.map_adj_iff.mp hn, mt c.map_adj_iff.mp (fun h ↦ hn h.symm),
    absurd rfl hne]

end SharedHelpers

/-! ### 2. `(P₂ + P₃, gem)`-Free Graphs Containing `F₁'` -/

section LemmaF11

variable {V : Type*} {G : SimpleGraph V}

/-- Around an induced `C₅` in a `(P₂ + P₃, gem)`-free graph, any clique `K ⊆ setX c 0` of size at
least `3` is complete to any clique `K' ⊆ setX c 1` of size at least `3`. -/
theorem claim_F11_S_clique (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    {K K' : Set V} (hK_sub : K ⊆ setX c 0) (hK'_sub : K' ⊆ setX c 1)
    (hK_clq : G.IsClique K) (hK'_clq : G.IsClique K')
    (hK3 : 3 ≤ K.ncard) (hK'3 : 3 ≤ K'.ncard) :
    AreComplete G K K' := by
  have miss_le_one_right : ∀ u ∈ setX c 0, ∀ v ∈ setX c 1, ∀ w ∈ setX c 1,
      G.Adj v w → ¬ G.Adj u v → G.Adj u w := by
    intro u hu v hv w hw hvw hnuv
    by_contra hnuw
    exact not_p2p3_f1 hG v w (c 1) u (c 4) (c.injective.ne (by decide)) hvw
      ((hu.2 1).mpr (.inr rfl)).symm ((hu.2 4).mpr (.inl rfl))
      (mt c.map_adj_iff.mp (by decide))
      (mt (hv.2 1).mp (by decide)) (fun h ↦ hnuv h.symm) (mt (hv.2 4).mp (by decide))
      (mt (hw.2 1).mp (by decide)) (fun h ↦ hnuw h.symm) (mt (hw.2 4).mp (by decide))
  have miss_le_one_left : ∀ u' ∈ setX c 1, ∀ x ∈ setX c 0, ∀ y ∈ setX c 0,
      G.Adj x y → ¬ G.Adj x u' → G.Adj y u' := by
    intro u' hu' x hx y hy hxy hnxu'
    by_contra hnyu'
    exact not_p2p3_f1 hG x y (c 0) u' (c 2) (c.injective.ne (by decide)) hxy
      ((hu'.2 0).mpr (.inl rfl)).symm ((hu'.2 2).mpr (.inr rfl))
      (mt c.map_adj_iff.mp (by decide))
      (mt (hx.2 0).mp (by decide)) hnxu' (mt (hx.2 2).mp (by decide))
      (mt (hy.2 0).mp (by decide)) hnyu' (mt (hy.2 2).mp (by decide))
  intro a ha a' ha'
  by_contra hnaa'
  have ha0 : a ∈ setX c 0 := hK_sub ha
  have ha'1 : a' ∈ setX c 1 := hK'_sub ha'
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < K.ncard) a
  have hb0 : b ∈ setX c 0 := hK_sub hb
  have hab : G.Adj a b := hK_clq ha hb hba.symm
  have hba' : G.Adj b a' := miss_le_one_left a' ha'1 a ha0 b hb0 hab hnaa'
  have hdiff_card : 2 ≤ (K' \ {a'}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem ha']
    omega
  obtain ⟨x₁, hx₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (K' \ {a'}).ncard ≠ 0)
  obtain ⟨x₂, hx₂, hx₂₁⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (K' \ {a'}).ncard) x₁
  have hadj_a_diff : ∀ z ∈ K' \ {a'}, G.Adj a z := fun z ⟨hzK', hza'⟩ ↦
    miss_le_one_right a ha0 a' ha'1 z (hK'_sub hzK') (hK'_clq ha' hzK' (Ne.symm hza')) hnaa'
  have hx₁₂ : G.Adj x₁ x₂ := hK'_clq hx₁.1 hx₂.1 hx₂₁.symm
  have hb_ex : ∃ b' ∈ K' \ {a'}, G.Adj b b' := by
    by_cases hbx₁ : G.Adj b x₁
    · exact ⟨x₁, hx₁, hbx₁⟩
    · exact ⟨x₂, hx₂, miss_le_one_right b hb0 x₁ (hK'_sub hx₁.1) x₂ (hK'_sub hx₂.1) hx₁₂ hbx₁⟩
  obtain ⟨b', hb', hbb'⟩ := hb_ex
  have hb'1 : b' ∈ setX c 1 := hK'_sub hb'.1
  have hab' : G.Adj a b' := hadj_a_diff b' hb'
  have hb'a' : G.Adj b' a' := hK'_clq hb'.1 ha' hb'.2
  have ha_ne_a' : a ≠ a' := fun h ↦
    Set.disjoint_left.mp
      (pairwise_disjoint_cycleFivePartSet c (by decide : CycleFivePart.partX 0 ≠ .partX 1))
      ha0 (h ▸ ha'1)
  exact not_gem_f1 hG b' a b a' (c 2)
    ha_ne_a' (fun h ↦ ha0.1 ⟨2, h.symm⟩) (fun h ↦ hb0.1 ⟨2, h.symm⟩)
    hab'.symm hbb'.symm hb'a' ((hb'1.2 2).mpr (.inr rfl))
    hab hba' ((ha'1.2 2).mpr (.inr rfl))
    hnaa' (mt (ha0.2 2).mp (by decide)) (mt (hb0.2 2).mp (by decide))

private lemma areComplete_bigVerts_setX_zero_setR_one (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    AreComplete G (bigVerts G (setX c 0)) (setR c 1) := by
  rw [setR_def, areComplete_union_right]
  refine ⟨?_, areComplete_singleton_right.mpr fun x hx ↦ (hx.1.2 1).mpr (.inr rfl)⟩
  simpa using (lem_YZ_M7_bigVerts hG c 1).2.2

private lemma areComplete_setR_zero_bigVerts_setX_one (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    AreComplete G (setR c 0) (bigVerts G (setX c 1)) := by
  rw [setR_def, areComplete_union_left]
  refine ⟨((lem_YZ_M7_bigVerts hG c 0).2.1).symm,
    areComplete_singleton_left.mpr fun x hx ↦ ((hx.1.2 0).mpr (.inl rfl)).symm⟩

private lemma areComplete_setR_two_bigVerts_setX_one (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    AreComplete G (setR c 2) (bigVerts G (setX c 1)) := by
  rw [setR_def, areComplete_union_left]
  refine ⟨?_, areComplete_singleton_left.mpr fun x hx ↦ ((hx.1.2 2).mpr (.inr rfl)).symm⟩
  have h := ((lem_YZ_M7_bigVerts hG c 2).2.2).symm
  simpa using h

private lemma cliqueNum_add_le_induce_union_setX [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) {Rleft : Set V}
    (hRleft_comp : AreComplete G Rleft (setR c 1 ∪ bigVerts G (setX c 1)))
    (hRleft_ge2 : 2 ≤ (G.induce Rleft).cliqueNum)
    (hR1_ge2 : 2 ≤ (G.induce (setR c 1)).cliqueNum) :
    max (G.induce Rleft).cliqueNum (G.induce (bigVerts G (setX c 0))).cliqueNum +
      max (G.induce (setR c 1)).cliqueNum (G.induce (bigVerts G (setX c 1))).cliqueNum ≤
      (G.induce ((Rleft ∪ bigVerts G (setX c 0)) ∪
        (setR c 1 ∪ bigVerts G (setX c 1)))).cliqueNum := by
  classical
  set X₀' := bigVerts G (setX c 0)
  set X₁' := bigVerts G (setX c 1)
  set U := (Rleft ∪ X₀') ∪ (setR c 1 ∪ X₁')
  have hq2_le : max (G.induce (setR c 1)).cliqueNum (G.induce X₁').cliqueNum ≤
      (G.induce (setR c 1 ∪ X₁')).cliqueNum :=
    max_le (cliqueNum_induce_mono Set.subset_union_left)
      (cliqueNum_induce_mono Set.subset_union_right)
  by_cases hX0 : (G.induce X₀').cliqueNum ≤ (G.induce Rleft).cliqueNum
  · rw [max_eq_left hX0]
    have h1 := cliqueNum_induce_add_le_of_areComplete hRleft_comp
    have h2 : (G.induce (Rleft ∪ (setR c 1 ∪ X₁'))).cliqueNum ≤ (G.induce U).cliqueNum :=
      cliqueNum_induce_mono fun x hx ↦ hx.elim (fun h ↦ .inl (.inl h)) .inr
    omega
  · push Not at hX0
    rw [max_eq_right hX0.le]
    by_cases hX1 : (G.induce X₁').cliqueNum ≤ (G.induce (setR c 1)).cliqueNum
    · rw [max_eq_left hX1]
      have h1 := cliqueNum_induce_add_le_of_areComplete
        (areComplete_bigVerts_setX_zero_setR_one hG c)
      have h2 : (G.induce (X₀' ∪ setR c 1)).cliqueNum ≤ (G.induce U).cliqueNum :=
        cliqueNum_induce_mono fun x hx ↦ hx.elim (fun h ↦ .inl (.inr h)) (fun h ↦ .inr (.inl h))
      dsimp only [X₀'] at *; omega
    · push Not at hX1
      rw [max_eq_right hX1.le]
      obtain ⟨K, hK⟩ := (G.induce X₀').exists_isNClique_cliqueNum
      obtain ⟨K', hK'⟩ := (G.induce X₁').exists_isNClique_cliqueNum
      let KS : Set V := Subtype.val '' (K : Set X₀')
      let K'S : Set V := Subtype.val '' (K' : Set X₁')
      have hKS_clq : G.IsClique KS := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact hK.isClique ha hb (Subtype.coe_ne_coe.mp hne)
      have hK'S_clq : G.IsClique K'S := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact hK'.isClique ha hb (Subtype.coe_ne_coe.mp hne)
      have hKS_card : KS.ncard = (G.induce X₀').cliqueNum := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hK.card_eq]
      have hK'S_card : K'S.ncard = (G.induce X₁').cliqueNum := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hK'.card_eq]
      have hKS_sub : KS ⊆ setX c 0 := by rintro _ ⟨a, _, rfl⟩; exact a.2.1
      have hK'S_sub : K'S ⊆ setX c 1 := by rintro _ ⟨a, _, rfl⟩; exact a.2.1
      have hcomp := claim_F11_S_clique hG c hKS_sub hK'S_sub hKS_clq hK'S_clq
        (by omega) (by omega)
      have h1 := cliqueNum_induce_add_le_of_areComplete hcomp
      rw [cliqueNum_induce_eq_ncard_of_isClique hKS_clq,
        cliqueNum_induce_eq_ncard_of_isClique hK'S_clq, hKS_card, hK'S_card] at h1
      have hsub : KS ∪ K'S ⊆ U := by
        rintro _ (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩)
        exacts [.inl (.inr a.2), .inr (.inr a.2)]
      exact h1.trans (cliqueNum_induce_mono hsub)

private lemma areComplete_setR_zero_one_setZ_three (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) :
    AreComplete G (setR c 0 ∪ setR c 1) (setZ c 3) := by
  rw [areComplete_union_left, setR_def, setR_def, areComplete_union_left, areComplete_union_left]
  refine ⟨⟨?_, areComplete_singleton_left.mpr fun z hz ↦ ((hz.2 0).mpr (.inr (.inr rfl))).symm⟩,
    ⟨?_, areComplete_singleton_left.mpr fun z hz ↦ ((hz.2 1).mpr (.inl rfl)).symm⟩⟩
  · exact (lem_YZ_M3 hG c 0).2.mono_right Set.subset_union_right
  · exact (lem_YZ_M3 hG c 1).2.mono_right
      (Set.subset_union_of_subset_left Set.subset_union_right _)

/-- When `setY c 0` and `setY c 1` are nonempty around `c`, `G` contains a clique of size
`q₁ + q₂ + q₃` where `q₁ = max(ω(G[R₀]), ω(G[R₂]), ω(G[X₀']))`,
`q₂ = max(ω(G[R₁]), ω(G[X₁']))`, and `q₃ = ω(G[Z₃])`. -/
theorem claim_F11_clique_bound_of_setY3_empty [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty) :
    max (max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum)
        (G.induce (bigVerts G (setX c 0))).cliqueNum +
      max (G.induce (setR c 1)).cliqueNum (G.induce (bigVerts G (setX c 1))).cliqueNum +
      (G.induce (setZ c 3)).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨y₀, hy₀⟩ := hY0
  obtain ⟨y₁, hy₁⟩ := hY1
  have hR0_ge2 : 2 ≤ (G.induce (setR c 0)).cliqueNum :=
    two_le_cliqueNum_induce_of_adj (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))
  have hR1_ge2 : 2 ≤ (G.induce (setR c 1)).cliqueNum :=
    two_le_cliqueNum_induce_of_adj (S := setR c 1) (.inl hy₁) (.inr rfl)
      ((hy₁.2 1).mpr (.inr (.inl rfl)))
  by_cases hZ3 : (setZ c 3).Nonempty
  · have hM2 := (lem_YZ_M2 hG c 3).resolve_left hZ3.ne_empty
    have hY2_emp : setY c 2 = ∅ :=
      Set.subset_empty_iff.mp (hM2 ▸ Set.subset_union_right)
    have hR2_eq1 : (G.induce (setR c 2)).cliqueNum = 1 := by
      rw [setR_def, hY2_emp, Set.empty_union, cliqueNum_induce_singleton]
    have hmaxR : max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum =
        (G.induce (setR c 0)).cliqueNum :=
      max_eq_left (by omega)
    rw [hmaxR]
    have hcomp_R0 : AreComplete G (setR c 0) (setR c 1 ∪ bigVerts G (setX c 1)) :=
      areComplete_union_right.mpr
        ⟨areComplete_setR_add_one hG c 0, areComplete_setR_zero_bigVerts_setX_one hG c⟩
    have hS0 := cliqueNum_add_le_induce_union_setX hG c hcomp_R0 hR0_ge2 hR1_ge2
    set S₀ := (setR c 0 ∪ bigVerts G (setX c 0)) ∪ (setR c 1 ∪ bigVerts G (setX c 1))
    have hcomp_Z3 : AreComplete G S₀ (setZ c 3) := by
      have h01 := areComplete_setR_zero_one_setZ_three hG c
      rw [areComplete_union_left] at h01
      refine areComplete_union_left.mpr ⟨areComplete_union_left.mpr ⟨h01.1, ?_⟩,
        areComplete_union_left.mpr ⟨h01.2, ?_⟩⟩
      · exact (lem_YZ_M8_bigVerts hG c 0).mono_right Set.subset_union_right
      · exact (lem_YZ_M8_bigVerts hG c 1).mono_right Set.subset_union_left
    have hadd := cliqueNum_induce_add_le_cliqueNum hcomp_Z3
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hZ3
    rw [hZ3, cliqueNum_induce_empty, add_zero]
    set R₀₂ := setR c 0 ∪ setR c 2
    have hcomp_R02 : AreComplete G R₀₂ (setR c 1 ∪ bigVerts G (setX c 1)) :=
      areComplete_union_left.mpr
        ⟨areComplete_union_right.mpr
          ⟨areComplete_setR_add_one hG c 0, areComplete_setR_zero_bigVerts_setX_one hG c⟩,
         areComplete_union_right.mpr
          ⟨areComplete_setR_sub_one hG c 2, areComplete_setR_two_bigVerts_setX_one hG c⟩⟩
    have hR02_ge2 : 2 ≤ (G.induce R₀₂).cliqueNum :=
      hR0_ge2.trans (cliqueNum_induce_mono Set.subset_union_left)
    have hmax_le : max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum ≤
        (G.induce R₀₂).cliqueNum :=
      max_le (cliqueNum_induce_mono Set.subset_union_left)
        (cliqueNum_induce_mono Set.subset_union_right)
    have hS := cliqueNum_add_le_induce_union_setX hG c hcomp_R02 hR02_ge2 hR1_ge2
    have hU := G.cliqueNum_induce_le ((R₀₂ ∪ bigVerts G (setX c 0)) ∪
      (setR c 1 ∪ bigVerts G (setX c 1)))
    omega

private lemma chromaticNumber_induce_AXR_le {A X R : Set V} {q : ℕ}
    (hq2 : 2 ≤ q) (hindA : G.IsIndepSet A)
    (hanti_AX' : AreAnticomplete G A (bigVerts G X))
    (hanti_AR : AreAnticomplete G A R) (hanti_XR : AreAnticomplete G X R)
    (hX'_le : (G.induce (bigVerts G X)).chromaticNumber ≤ (q : ℕ∞))
    (hR_le : (G.induce R).chromaticNumber ≤ (q : ℕ∞)) :
    (G.induce (A ∪ X ∪ R)).chromaticNumber ≤ (q : ℕ∞) := by
  let M := bigVerts G X ∪ R
  let N := A ∪ (X \ bigVerts G X)
  have hcov : A ∪ X ∪ R ⊆ M ∪ N := by
    rintro u ((ha | hx) | hr)
    · exact .inr (.inl ha)
    · by_cases hx' : u ∈ bigVerts G X
      · exact .inl (.inl hx')
      · exact .inr (.inr ⟨hx, hx'⟩)
    · exact .inl (.inr hr)
  have hanti_MN : AreAnticomplete G M N :=
    areAnticomplete_union_left.mpr
      ⟨areAnticomplete_union_right.mpr ⟨hanti_AX'.symm, areAnticomplete_bigVerts_diff G X⟩,
       areAnticomplete_union_right.mpr ⟨hanti_AR.symm, (hanti_XR.mono_left Set.sdiff_subset).symm⟩⟩
  have hM : (G.induce M).chromaticNumber ≤ (q : ℕ∞) :=
    (chromaticNumber_induce_union_le_max_of_areAnticomplete
      (hanti_XR.mono_left (bigVerts_subset G X))).trans (max_le hX'_le hR_le)
  have hN : (G.induce N).chromaticNumber ≤ (q : ℕ∞) :=
    chromaticNumber_induce_union_le.trans
      ((add_le_add (chromaticNumber_le_one_of_isIndepSet hindA)
        (chromaticNumber_le_one_of_isIndepSet (isIndepSet_diff_bigVerts G X))).trans
        (by exact_mod_cast hq2))
  exact (chromaticNumber_induce_mono hcov).trans
    ((chromaticNumber_induce_union_le_max_of_areAnticomplete hanti_MN).trans (max_le hM hN))

/-- First induced coloring bound when `setY c 0` and `setY c 1` are nonempty:
`χ(G[A₅ ∪ X₁ ∪ R₁ ∪ R₃]) ≤ max(ω(G[R₀]), ω(G[R₂]), ω(G[X₀']))`. -/
theorem claim_F11_color_first [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty) :
    (G.induce (setA c 4 ∪ setX c 0 ∪ setR c 0 ∪ setR c 2)).chromaticNumber ≤
      ((max (max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum)
        (G.induce (bigVerts G (setX c 0))).cliqueNum : ℕ) : ℕ∞) := by
  obtain ⟨y₀, hy₀⟩ := hY0; obtain ⟨y₁, hy₁⟩ := hY1
  set q₁ := max (max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum)
    (G.induce (bigVerts G (setX c 0))).cliqueNum
  have hq1_ge2 : 2 ≤ q₁ :=
    (two_le_cliqueNum_induce_of_adj (S := setR c 0) (.inl hy₀) (.inr rfl)
      ((hy₀.2 0).mpr (.inr (.inl rfl)))).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hanti_X0_R02 : AreAnticomplete G (setX c 0) (setR c 0 ∪ setR c 2) := by
    rw [areAnticomplete_union_right, setR_def, setR_def,
      areAnticomplete_union_right, areAnticomplete_union_right]
    refine ⟨⟨fun u hu v hv ↦ ato_O1 hG c 0 (.inr hu) (.inr hv),
        areAnticomplete_singleton_right.mpr fun u hu ↦ mt (hu.2 0).mp (by decide)⟩,
      ⟨fun u hu v hv _ ↦ ?_,
        areAnticomplete_singleton_right.mpr fun u hu ↦ mt (hu.2 2).mp (by decide)⟩⟩
    exact Set.eq_empty_iff_forall_notMem.mp
      ((lem_YZ_M1 hG c 2).resolve_left (Set.Nonempty.ne_empty ⟨v, hv⟩)) u (.inr hu)
  have hanti_A4_X0' : AreAnticomplete G (setA c 4) (bigVerts G (setX c 0)) := fun a ha x hx hadj ↦
    not_gem_f1 hG x (c 4) a y₁ (c 1)
      (fun h ↦ hy₁.1 ⟨4, h⟩) (c.injective.ne (by decide)) (fun h ↦ ha.1 ⟨1, h.symm⟩)
      ((hx.1.2 4).mpr (.inl rfl)) hadj.symm ((lem_YZ_M7_bigVerts hG c 1).2.2 hx hy₁)
      ((hx.1.2 1).mpr (.inr rfl)) ((ha.2 4).mpr rfl).symm (ato_O2 hG c 1 (.inr ha) (.inr hy₁))
      ((hy₁.2 1).mpr (.inr (.inl rfl))) (fun h ↦ mt (hy₁.2 4).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide)) (mt (ha.2 1).mp (by decide))
  have hanti_A4_R02 : AreAnticomplete G (setA c 4) (setR c 0 ∪ setR c 2) := by
    rw [areAnticomplete_union_right, setR_def, setR_def,
      areAnticomplete_union_right, areAnticomplete_union_right]
    refine ⟨⟨fun a ha v hv ↦ ato_O1 hG c 0 (.inl (.inr ha)) (.inr hv),
        areAnticomplete_singleton_right.mpr fun a ha ↦ mt (ha.2 0).mp (by decide)⟩,
      ⟨fun a ha v hv _ ↦ ?_,
        areAnticomplete_singleton_right.mpr fun a ha ↦ mt (ha.2 2).mp (by decide)⟩⟩
    exact Set.eq_empty_iff_forall_notMem.mp (lem_YZ_M5 hG c 1 ⟨y₁, hy₁⟩ ⟨v, hv⟩) a ha
  have hR02_le : (G.induce (setR c 0 ∪ setR c 2)).chromaticNumber ≤ (q₁ : ℕ∞) := by
    have hanti02 : AreAnticomplete G (setR c 0) (setR c 2) := areAnticomplete_setR_add_two hG c 0
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hanti02).trans ?_
    rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setR hG c 0),
      chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setR hG c 2)]
    exact max_le (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _)))
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  have hX0'_le : (G.induce (bigVerts G (setX c 0))).chromaticNumber ≤ (q₁ : ℕ∞) := by
    rw [chromaticNumber_induce_bigVerts_setX_eq_cliqueNum hG c 0]
    exact Nat.cast_le.mpr (le_max_right _ _)
  rw [Set.union_assoc (setA c 4 ∪ setX c 0)]
  exact chromaticNumber_induce_AXR_le hq1_ge2
    (indep_sub_f1 (ato_O3 hG c 4) fun _ h ↦ .inl (.inl (.inl h)))
    hanti_A4_X0' hanti_A4_R02 hanti_X0_R02 hX0'_le hR02_le

/-- Second induced coloring bound when `setY c 0` and `setY c 1` are nonempty:
`χ(G[A₃ ∪ X₂ ∪ R₂ ∪ {v₄}]) ≤ max(ω(G[R₁]), ω(G[X₁']))`. -/
theorem claim_F11_color_second [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty) :
    (G.induce (setA c 2 ∪ setX c 1 ∪ setR c 1 ∪ {c 3})).chromaticNumber ≤
      ((max (G.induce (setR c 1)).cliqueNum
        (G.induce (bigVerts G (setX c 1))).cliqueNum : ℕ) : ℕ∞) := by
  obtain ⟨y₀, hy₀⟩ := hY0; obtain ⟨y₁, hy₁⟩ := hY1
  set q₂ := max (G.induce (setR c 1)).cliqueNum (G.induce (bigVerts G (setX c 1))).cliqueNum
  have hq2_ge2 : 2 ≤ q₂ :=
    (two_le_cliqueNum_induce_of_adj (S := setR c 1) (.inl hy₁) (.inr rfl)
      ((hy₁.2 1).mpr (.inr (.inl rfl)))).trans (le_max_left _ _)
  have hanti_X1_R1c3 : AreAnticomplete G (setX c 1) (setR c 1 ∪ {c 3}) := by
    rw [areAnticomplete_union_right, setR_def, areAnticomplete_union_right]
    exact ⟨⟨fun u hu v hv ↦ ato_O1 hG c 1 (.inr hu) (.inr hv),
        areAnticomplete_singleton_right.mpr fun u hu ↦ mt (hu.2 1).mp (by decide)⟩,
      areAnticomplete_singleton_right.mpr fun u hu ↦ mt (hu.2 3).mp (by decide)⟩
  have hanti_A2_X1' : AreAnticomplete G (setA c 2) (bigVerts G (setX c 1)) := fun a ha x hx hadj ↦
    not_gem_f1 hG x (c 2) a y₀ (c 0)
      (fun h ↦ hy₀.1 ⟨2, h⟩) (c.injective.ne (by decide)) (fun h ↦ ha.1 ⟨0, h.symm⟩)
      ((hx.1.2 2).mpr (.inr rfl)) hadj.symm ((lem_YZ_M7_bigVerts hG c 0).2.1 hx hy₀)
      ((hx.1.2 0).mpr (.inl rfl)) ((ha.2 2).mpr rfl).symm (ato_O2 hG c 0 (.inl ha) (.inr hy₀))
      ((hy₀.2 0).mpr (.inr (.inl rfl))) (fun h ↦ mt (hy₀.2 2).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide)) (mt (ha.2 0).mp (by decide))
  have hanti_A2_R1c3 : AreAnticomplete G (setA c 2) (setR c 1 ∪ {c 3}) := by
    rw [areAnticomplete_union_right, setR_def, areAnticomplete_union_right]
    exact ⟨⟨fun a ha v hv ↦ ato_O1 hG c 1 (.inl (.inl ha)) (.inr hv),
        areAnticomplete_singleton_right.mpr fun a ha ↦ mt (ha.2 1).mp (by decide)⟩,
      areAnticomplete_singleton_right.mpr fun a ha ↦ mt (ha.2 3).mp (by decide)⟩
  have hR1c3_le : (G.induce (setR c 1 ∪ {c 3})).chromaticNumber ≤ (q₂ : ℕ∞) := by
    have hanti : AreAnticomplete G (setR c 1) {c 3} :=
      (areAnticomplete_setR_add_two hG c 1).mono_right fun _ h ↦ .inr h
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hanti).trans (max_le ?_ ?_)
    · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setR hG c 1)]
      exact Nat.cast_le.mpr (le_max_left _ _)
    · exact (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton (c 3))).trans
        (by exact_mod_cast (by omega : 1 ≤ q₂))
  have hX1'_le : (G.induce (bigVerts G (setX c 1))).chromaticNumber ≤ (q₂ : ℕ∞) := by
    rw [chromaticNumber_induce_bigVerts_setX_eq_cliqueNum hG c 1]
    exact Nat.cast_le.mpr (le_max_right _ _)
  rw [Set.union_assoc (setA c 2 ∪ setX c 1)]
  exact chromaticNumber_induce_AXR_le hq2_ge2
    (indep_sub_f1 (ato_O3 hG c 2) fun _ h ↦ .inl (.inl (.inl h)))
    hanti_A2_X1' hanti_A2_R1c3 hanti_X1_R1c3 hX1'_le hR1c3_le

private lemma mem_f11_reduced_parts (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty) (hY4 : setY c 4 = ∅) (v : V) :
    v ∈ setR c 0 ∨ v ∈ setR c 1 ∨ v ∈ setY c 2 ∨ v = c 2 ∨ v ∈ setY c 3 ∨ v = c 3 ∨
      v ∈ setX c 0 ∨ v ∈ setX c 1 ∨ v ∈ setA c 2 ∨ v ∈ setA c 4 ∨
      v ∈ setZ c 3 ∨ v ∈ setA c 0 ∪ setA c 1 ∪ setB c 0 ∪ setT c ∪ {c 4} := by
  have hM1_0 := (lem_YZ_M1 hG c 0).resolve_left hY0.ne_empty
  have hM1_1 := (lem_YZ_M1 hG c 1).resolve_left hY1.ne_empty
  have hA3 : setA c 3 = ∅ := lem_YZ_M5 hG c 0 hY0 hY1
  have hZ_emp : ∀ i : Fin 5, i ≠ 3 → setZ c i = ∅ := fun i hi ↦ by
    refine (lem_YZ_M2 hG c i).resolve_right fun h ↦ ?_
    fin_cases i
    · exact hY1.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
    · exact hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
    · exact hY1.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
    · exact hi rfl
    · exact hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
        Set.subset_union_right _))
  rcases mem_cycleFive_partition hG c v with
      ⟨i, rfl⟩ | hAv | hBv | hXv | hYv | hZv | hTv
  · rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    exacts [.inl (.inr rfl), .inr (.inl (.inr rfl)), .inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr (.inr (.inl rfl))))),
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))]
  · obtain ⟨i, hi⟩ := mem_unionA.mp hAv
    rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inl (.inl (.inl hi))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inl (.inl (.inr hi))))))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hi))))))))
    · rw [hA3] at hi; exact hi.elim
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hi)))))))))
  · obtain ⟨i, hi⟩ := mem_unionB.mp hBv
    fin_cases i
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inl (.inr hi)))))))))))))
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inl (.inl hi)))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_1 v (.inl (.inl (.inl hi)))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inl (.inr hi)))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_1 v (.inl (.inl (.inr hi)))).elim
  · obtain ⟨i, hi⟩ := mem_unionX.mp hXv
    fin_cases i
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hi))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hi)))))))
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inr hi))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inr hi)).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_1 v (.inr hi)).elim
  · obtain ⟨i, hi⟩ := mem_unionY.mp hYv
    rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl hi)
    · exact .inr (.inl (.inl hi))
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr (.inr (.inl hi))))
    · rw [hY4] at hi; exact hi.elim
  · obtain ⟨i, hi⟩ := mem_unionZ.mp hZv
    rcases eq_or_ne i 3 with rfl | hne
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hi))))))))))
    · rw [hZ_emp i hne] at hi; exact hi.elim
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (.inr hTv))))))))))))

private lemma isIndepSet_f11_stable (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    G.IsIndepSet (setA c 0 ∪ setA c 1 ∪ setB c 0 ∪ setT c ∪ {c 2, c 4}) := by
  refine isIndepSet_union_of_areAnticomplete (ato_O3 hG c 0)
    (isIndepSet_pair_nonadj c (by decide : ¬ (cycleGraph 5).Adj 2 4)) ?_
  rintro u (((h | h) | h) | h) v (rfl | rfl)
  exacts [mt (h.2 2).mp (by decide), mt (h.2 4).mp (by decide),
    mt (h.2 2).mp (by decide), mt (h.2 4).mp (by decide),
    mt (h.2 2).mp (by decide), mt (h.2 4).mp (by decide),
    h.2 2, h.2 4]

private lemma chromaticNumber_le_of_F11_setY3_nonempty [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty)
    (hY3 : (setY c 3).Nonempty) (hY4 : setY c 4 = ∅)
    (hW3 : {j : Fin 5 | (setY c j).Nonempty}.ncard ≤ 3) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨y₀, hy₀⟩ := hY0
  obtain ⟨y₁, hy₁⟩ := hY1
  obtain ⟨u, hu⟩ := hY3
  have hY2 : setY c 2 = ∅ := by
    by_contra hne
    have hY2' : (setY c 2).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    let S4 : Set (Fin 5) := {0, 1, 2, 3}
    have hsub : S4 ⊆ {j : Fin 5 | (setY c j).Nonempty} := by
      rintro j (rfl | rfl | rfl | rfl)
      exacts [⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, hY2', ⟨u, hu⟩]
    have h4 : S4.ncard = 4 := by
      dsimp [S4]
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
        Set.ncard_pair (by decide)]
    have hle := Set.ncard_le_ncard hsub
    omega
  have hM1_3 := (lem_YZ_M1 hG c 3).resolve_left (Set.Nonempty.ne_empty ⟨u, hu⟩)
  have hX0 : setX c 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hM1_3 x (.inl (.inr hx))
  have hX1 : setX c 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hM1_3 x (.inr hx)
  have hA2 : setA c 2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro w hw
    have hwy₀ : G.Adj w y₀ := ato_O2 hG c 0 (.inl hw) (.inr hy₀)
    have hnwu : ¬ G.Adj w u := ato_O1 hG c 3 (.inl (.inr hw)) (.inr hu)
    have hnuy₀ : ¬ G.Adj u y₀ := lem_YZ_M4 hG c 3 hu (.inl (.inl hy₀))
    exact not_p2p3_f1 hG u (c 3) w y₀ (c 0) (fun h ↦ hw.1 ⟨0, h.symm⟩)
      ((hu.2 3).mpr (.inr (.inl rfl))) hwy₀ ((hy₀.2 0).mpr (.inr (.inl rfl)))
      (mt (hw.2 0).mp (by decide))
      (fun h ↦ hnwu h.symm) hnuy₀ (mt (hu.2 0).mp (by decide))
      (fun h ↦ mt (hw.2 3).mp (by decide) h.symm)
      (fun h ↦ mt (hy₀.2 3).mp (by decide) h.symm) (mt c.map_adj_iff.mp (by decide))
  have hA4 : setA c 4 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro w hw
    have hwy₁ : G.Adj w y₁ := ato_O2 hG c 1 (.inr hw) (.inr hy₁)
    have hnwu : ¬ G.Adj w u := ato_O1 hG c 3 (.inl (.inl hw)) (.inr hu)
    have hnuy₁ : ¬ G.Adj u y₁ := lem_YZ_M4 hG c 3 hu (.inl (.inr hy₁))
    exact not_p2p3_f1 hG u (c 3) w y₁ (c 1) (fun h ↦ hw.1 ⟨1, h.symm⟩)
      ((hu.2 3).mpr (.inr (.inl rfl))) hwy₁ ((hy₁.2 1).mpr (.inr (.inl rfl)))
      (mt (hw.2 1).mp (by decide))
      (fun h ↦ hnwu h.symm) hnuy₁ (mt (hu.2 1).mp (by decide))
      (fun h ↦ mt (hw.2 3).mp (by decide) h.symm)
      (fun h ↦ mt (hy₁.2 3).mp (by decide) h.symm) (mt c.map_adj_iff.mp (by decide))
  set R₀₁ := setR c 0 ∪ setR c 1
  set R₃ := setR c 3
  let I₀ := setA c 0 ∪ setA c 1 ∪ setB c 0 ∪ setT c ∪ {c 2, c 4}
  have hcov : (Set.univ : Set V) ⊆ (R₀₁ ∪ R₃) ∪ setZ c 3 ∪ I₀ := by
    intro v _
    rcases mem_f11_reduced_parts hG c ⟨y₀, hy₀⟩ ⟨y₁, hy₁⟩ hY4 v with
        hr0 | hr1 | hy2 | rfl | hy3 | rfl | hx0 | hx1 | ha2 | ha4 | hz3 | hI
    · exact .inl (.inl (.inl (.inl hr0)))
    · exact .inl (.inl (.inl (.inr hr1)))
    · rw [hY2] at hy2; exact hy2.elim
    · exact .inr (.inr (.inl rfl))
    · exact .inl (.inl (.inr (.inl hy3)))
    · exact .inl (.inl (.inr (.inr rfl)))
    · rw [hX0] at hx0; exact hx0.elim
    · rw [hX1] at hx1; exact hx1.elim
    · rw [hA2] at ha2; exact ha2.elim
    · rw [hA4] at ha4; exact ha4.elim
    · exact .inl (.inr hz3)
    · exact .inr (hI.elim .inl (fun h ↦ .inr (.inr h)))
  have hcl_R01 : G.IsClique R₀₁ :=
    isClique_union_of_areComplete (isClique_setR hG c 0) (isClique_setR hG c 1)
      (areComplete_setR_add_one hG c 0)
  have hanti_R : AreAnticomplete G R₀₁ R₃ :=
    areAnticomplete_union_left.mpr
      ⟨areAnticomplete_setR_sub_two hG c 0, areAnticomplete_setR_add_two hG c 1⟩
  have hchi_P : (G.induce (R₀₁ ∪ R₃)).chromaticNumber ≤
      ((max (G.induce R₀₁).cliqueNum (G.induce R₃).cliqueNum : ℕ) : ℕ∞) := by
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hanti_R).trans ?_
    rw [chromaticNumber_induce_eq_cliqueNum_of_isClique hcl_R01,
      chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setR hG c 3)]
    exact max_le (Nat.cast_le.mpr (le_max_left _ _)) (Nat.cast_le.mpr (le_max_right _ _))
  have hclq_bound : max (G.induce R₀₁).cliqueNum (G.induce R₃).cliqueNum +
      (G.induce (setZ c 3)).cliqueNum ≤ G.cliqueNum := by
    set q₃ := (G.induce (setZ c 3)).cliqueNum
    have hb1 : (G.induce R₀₁).cliqueNum + q₃ ≤ G.cliqueNum :=
      cliqueNum_induce_add_le_cliqueNum (areComplete_setR_zero_one_setZ_three hG c)
    have hb2 : (G.induce R₃).cliqueNum + q₃ ≤ G.cliqueNum := by
      rcases (show q₃ = 0 ∨ q₃ = 1 ∨ 2 ≤ q₃ by omega) with h0 | h1 | h2
      · rw [h0, add_zero]; exact G.cliqueNum_induce_le R₃
      · rw [h1]
        have hcomp : AreComplete G R₃ {c 2} := by
          rw [areComplete_singleton_right]
          rintro x (hx | rfl)
          · exact (hx.2 2).mpr (.inl rfl)
          · exact cycleFive_adj_sub_one c 3
        have hadd := cliqueNum_induce_add_le_cliqueNum hcomp
        rw [cliqueNum_induce_singleton (c 2)] at hadd
        exact hadd
      · have hbig := cliqueNum_induce_le_bigVerts_of_two_le h2
        have hadd := cliqueNum_induce_add_le_cliqueNum (areComplete_bigVerts_setZ_setR hG c 3)
        dsimp only [R₃, q₃] at *; omega
    omega
  calc G.chromaticNumber
      ≤ (G.induce (R₀₁ ∪ R₃)).chromaticNumber + (G.induce (setZ c 3)).chromaticNumber +
          (G.induce I₀).chromaticNumber := chromaticNumber_le_of_three_cover hcov
    _ ≤ ((max (G.induce R₀₁).cliqueNum (G.induce R₃).cliqueNum : ℕ) : ℕ∞) +
          ((G.induce (setZ c 3)).cliqueNum : ℕ∞) + 1 := by
        rw [(lem_per_L3 hG c 3).2.1]
        exact add_le_add (add_le_add hchi_P le_rfl)
          (chromaticNumber_le_one_of_isIndepSet (isIndepSet_f11_stable hG c))
    _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hclq_bound 1

private lemma chromaticNumber_le_of_F11_setY3_empty [Finite V] (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) (hY0 : (setY c 0).Nonempty) (hY1 : (setY c 1).Nonempty)
    (hY3 : setY c 3 = ∅) (hY4 : setY c 4 = ∅) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  let P₁ := setA c 4 ∪ setX c 0 ∪ setR c 0 ∪ setR c 2
  let P₂ := setA c 2 ∪ setX c 1 ∪ setR c 1 ∪ {c 3}
  let P₃ := setZ c 3
  let P₄ := setA c 0 ∪ setA c 1 ∪ setB c 0 ∪ setT c ∪ {c 4}
  have hcov : (Set.univ : Set V) ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄ := by
    intro v _
    rcases mem_f11_reduced_parts hG c hY0 hY1 hY4 v with
        hr0 | hr1 | hy2 | rfl | hy3 | rfl | hx0 | hx1 | ha2 | ha4 | hz3 | hI
    · exact .inl (.inl (.inl (.inl (.inr hr0))))
    · exact .inl (.inl (.inr (.inl (.inr hr1))))
    · exact .inl (.inl (.inl (.inr (.inl hy2))))
    · exact .inl (.inl (.inl (.inr (.inr rfl))))
    · rw [hY3] at hy3; exact hy3.elim
    · exact .inl (.inl (.inr (.inr rfl)))
    · exact .inl (.inl (.inl (.inl (.inl (.inr hx0)))))
    · exact .inl (.inl (.inr (.inl (.inl (.inr hx1)))))
    · exact .inl (.inl (.inr (.inl (.inl (.inl ha2)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl ha4)))))
    · exact .inl (.inr hz3)
    · exact .inr hI
  have hind_P4 : G.IsIndepSet P₄ :=
    indep_sub_f1 (isIndepSet_f11_stable hG c) fun x hx ↦
      hx.elim .inl (fun h ↦ .inr (.inr h))
  have hclq := claim_F11_clique_bound_of_setY3_empty hG c hY0 hY1
  calc G.chromaticNumber
      ≤ (G.induce P₁).chromaticNumber + (G.induce P₂).chromaticNumber +
          (G.induce P₃).chromaticNumber + (G.induce P₄).chromaticNumber :=
        chromaticNumber_le_of_four_cover hcov
    _ ≤ ((max (max (G.induce (setR c 0)).cliqueNum (G.induce (setR c 2)).cliqueNum)
            (G.induce (bigVerts G (setX c 0))).cliqueNum : ℕ) : ℕ∞) +
          ((max (G.induce (setR c 1)).cliqueNum
            (G.induce (bigVerts G (setX c 1))).cliqueNum : ℕ) : ℕ∞) +
          ((G.induce (setZ c 3)).cliqueNum : ℕ∞) + 1 := by
        rw [(lem_per_L3 hG c 3).2.1]
        exact add_le_add
          (add_le_add
            (add_le_add (claim_F11_color_first hG c hY0 hY1)
              (claim_F11_color_second hG c hY0 hY1))
            le_rfl)
          (chromaticNumber_le_one_of_isIndepSet hind_P4)
    _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hclq 1

/-- Every finite `(P₂ + P₃, gem)`-free graph admitting an induced `F₁'` embedding either belongs
to class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1Prime_embedding [Finite V]
    (hG : IsP2P3GemFree G) (e : specialF1Prime ↪g G) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨c₀, y₁, y₂, hne₁, hne₂, _, hy₁4, hy₁0, hy₁1, hny₁2, hny₁3,
    hy₂0, hy₂1, hy₂2, hny₂3, hny₂4, _⟩ := exists_of_specialF1Prime_embedding e
  have hy₁ : y₁ ∈ setY c₀ 0 := mem_setY_zero_of_adj hne₁ hy₁4 hy₁0 hy₁1 hny₁2 hny₁3
  have hy₂ : y₂ ∈ setY c₀ 1 := mem_setY_one_of_adj hne₂ hy₂0 hy₂1 hy₂2 hny₂3 hny₂4
  let W₀ := {j : Fin 5 | (setY c₀ j).Nonempty}
  have hW_le5 : W₀.ncard ≤ 5 :=
    (Set.ncard_le_ncard (Set.subset_univ W₀)).trans (by simp)
  rcases (show W₀.ncard = 5 ∨ W₀.ncard = 4 ∨ W₀.ncard ≤ 3 by omega) with h5 | h4 | hle3
  · exact .inl (lem_W45_five hG c₀ h5).1
  · exact .inr (lem_W45_four hG c₀ h4)
  · right
    suffices hred : ∀ c : cycleGraph 5 ↪g G, (setY c 0).Nonempty → (setY c 1).Nonempty →
        setY c 4 = ∅ → {j : Fin 5 | (setY c j).Nonempty}.ncard ≤ 3 →
        G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) by
      by_cases hY4 : (setY c₀ 4).Nonempty
      · have hY2_emp : setY c₀ 2 = ∅ := by
          by_contra hne
          have hY2 : (setY c₀ 2).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
          let S4 : Set (Fin 5) := {0, 1, 2, 4}
          have hsub : S4 ⊆ W₀ := by
            rintro j (rfl | rfl | rfl | rfl)
            exacts [⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, hY2, hY4]
          have h4' : S4.ncard = 4 := by
            dsimp [S4]
            rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
              Set.ncard_pair (by decide)]
          have hle := Set.ncard_le_ncard hsub
          omega
        let d := (c₀.comp (cycleFiveRotate 1).toEmbedding).comp cycleFiveReflect.toEmbedding
        have hd0 : (setY d 0).Nonempty := by
          rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; exact ⟨y₂, hy₂⟩
        have hd1 : (setY d 1).Nonempty := by
          rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; exact ⟨y₁, hy₁⟩
        have hd4 : setY d 4 = ∅ := by
          rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; exact hY2_emp
        have hdW : {j : Fin 5 | (setY d j).Nonempty}.ncard ≤ 3 := by
          have himg : (fun j : Fin 5 ↦ -j + 1) '' {j : Fin 5 | (setY d j).Nonempty} = W₀ := by
            ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, d, setY_comp_cycleFiveReflect,
              setY_comp_cycleFiveRotate, W₀]
            refine ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj, fun hk ↦ ⟨1 - k, ?_, by fin_cases k <;> decide⟩⟩
            rwa [show -(1 - k) + 1 = k by fin_cases k <;> decide]
          have hinj : Injective (fun j : Fin 5 ↦ -j + 1) := by decide
          rw [← Set.ncard_image_of_injective _ hinj, himg]
          exact hle3
        exact hred d hd0 hd1 hd4 hdW
      · exact hred c₀ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ (Set.not_nonempty_iff_eq_empty.mp hY4) hle3
    intro c hY0 hY1 hY4 hW3
    by_cases hY3 : (setY c 3).Nonempty
    · exact chromaticNumber_le_of_F11_setY3_nonempty hG c hY0 hY1 hY3 hY4 hW3
    · exact chromaticNumber_le_of_F11_setY3_empty hG c hY0 hY1
        (Set.not_nonempty_iff_eq_empty.mp hY3) hY4

/-- Every finite `(P₂ + P₃, gem)`-free graph containing `F₁'` as an induced subgraph either belongs
to class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1Prime [Finite V]
    (hG : IsP2P3GemFree G) (hF1' : Nonempty (specialF1Prime ↪g G)) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨e⟩ := hF1'
  exact inClassC_or_chromaticNumber_le_of_specialF1Prime_embedding hG e

end LemmaF11

/-! ### 3. `(P₂ + P₃, gem)`-Free Graphs Containing `F₁''` -/

section LemmaF12

variable {V : Type*} {G : SimpleGraph V}

private lemma not_consec_setY_of_specialF1Prime_free (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (h0 : (setY c i).Nonempty) (h1 : (setY c (i + 1)).Nonempty) : False := by
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  let c' := c.comp (cycleFiveRotate i).toEmbedding
  have hu' : u ∈ setY c' 0 := by rw [setY_comp_cycleFiveRotate, zero_add]; exact hu
  have hv' : v ∈ setY c' 1 := by rw [setY_comp_cycleFiveRotate, add_comm 1 i]; exact hv
  have huv : G.Adj u v := (lem_YZ_M3 hG c' 0).2 hu' (.inl (.inl (.inl (.inl (.inl hv')))))
  exact ((isInducedSubgraphFree_iff G specialF1Prime).mp hF1').false
    (specialF1PrimeEmbedding c' u v
      ((hu'.2 4).mpr (.inl rfl)) ((hu'.2 0).mpr (.inr (.inl rfl)))
      ((hu'.2 1).mpr (.inr (.inr rfl))) (mt (hu'.2 2).mp (by decide)) (mt (hu'.2 3).mp (by decide))
      ((hv'.2 0).mpr (.inl rfl)) ((hv'.2 1).mpr (.inr (.inl rfl)))
      ((hv'.2 2).mpr (.inr (.inr rfl))) (mt (hv'.2 3).mp (by decide)) (mt (hv'.2 4).mp (by decide))
      huv)

/-- In an `F₁'`-free `(P₂ + P₃, gem)`-free graph with `setY c 0` and `setY c 2` nonempty,
`setY c 1`, `setY c 3`, and `setY c 4` are empty. -/
theorem claim_F12_setY_empty (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY2 : (setY c 2).Nonempty) :
    setY c 1 = ∅ ∧ setY c 3 = ∅ ∧ setY c 4 = ∅ := by
  refine ⟨Set.not_nonempty_iff_eq_empty.mp
      (not_consec_setY_of_specialF1Prime_free hG hF1' c 0 hY0),
    Set.not_nonempty_iff_eq_empty.mp
      (not_consec_setY_of_specialF1Prime_free hG hF1' c 2 hY2),
    Set.not_nonempty_iff_eq_empty.mp fun hY4 ↦
      not_consec_setY_of_specialF1Prime_free hG hF1' c 4 hY4 hY0⟩

/-- Around an induced `C₅` in a `(P₂ + P₃, gem)`-free graph with `setY c 0` and `setY c 2`
nonempty, `setA c 3` and `setA c 4` are empty. -/
theorem claim_F12_setA_empty (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY2 : (setY c 2).Nonempty) :
    setA c 3 = ∅ ∧ setA c 4 = ∅ := by
  have half : ∀ c' : cycleGraph 5 ↪g G, (setY c' 0).Nonempty → (setY c' 2).Nonempty →
      setA c' 3 = ∅ := by
    rintro c' ⟨y₁, hy₁⟩ ⟨y₃, hy₃⟩
    rw [Set.eq_empty_iff_forall_notMem]; intro a ha
    have hay₁ : G.Adj a y₁ := ato_O2 hG c' 0 (.inr ha) (.inr hy₁)
    have hnay₃ : ¬ G.Adj a y₃ := ato_O1 hG c' 2 (.inl (.inl ha)) (.inr hy₃)
    have hny₃₁ : ¬ G.Adj y₃ y₁ := (lem_YZ_M4 hG c' 0).symm (.inl (.inl hy₃)) hy₁
    exact not_p2p3_f1 hG y₃ (c' 2) a y₁ (c' 0) (fun h ↦ ha.1 ⟨0, h.symm⟩)
      ((hy₃.2 2).mpr (.inr (.inl rfl))) hay₁ ((hy₁.2 0).mpr (.inr (.inl rfl)))
      (mt (ha.2 0).mp (by decide))
      (fun h ↦ hnay₃ h.symm) hny₃₁ (mt (hy₃.2 0).mp (by decide))
      (fun h ↦ mt (ha.2 2).mp (by decide) h.symm)
      (fun h ↦ mt (hy₁.2 2).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
  refine ⟨half c hY0 hY2, ?_⟩
  let d := (c.comp (cycleFiveRotate 2).toEmbedding).comp cycleFiveReflect.toEmbedding
  have hd0 : (setY d 0).Nonempty := by
    rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; exact hY2
  have hd2 : (setY d 2).Nonempty := by
    rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; exact hY0
  have hd3 := half d hd0 hd2
  rwa [setA_comp_cycleFiveReflect, setA_comp_cycleFiveRotate] at hd3

/-- In an `F₁'`-free `(P₂ + P₃, gem)`-free graph with `(setY c 0).Nonempty`, `setX c 1` is a
stable set. -/
theorem claim_F12_isIndepSet_setX_one (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    G.IsIndepSet (setX c 1) := by
  obtain ⟨y₁, hy₁⟩ := hY0
  intro x hx x' hx' _ hadj
  have hx_big : x ∈ bigVerts G (setX c 1) := ⟨hx, x', hx', hadj⟩
  have hx'_big : x' ∈ bigVerts G (setX c 1) := ⟨hx', x, hx, hadj.symm⟩
  have hy₁x : G.Adj y₁ x := ((lem_YZ_M7_bigVerts hG c 0).2.1 hx_big hy₁).symm
  have hy₁x' : G.Adj y₁ x' := ((lem_YZ_M7_bigVerts hG c 0).2.1 hx'_big hy₁).symm
  let c' : cycleGraph 5 ↪g G :=
    cycleFiveEmbeddingOfVertices (c 0) x (c 2) (c 3) (c 4)
      ((hx.2 0).mpr (.inl rfl)).symm ((hx.2 2).mpr (.inr rfl))
      (c.map_adj_iff.mpr (by decide)) (c.map_adj_iff.mpr (by decide))
      (c.map_adj_iff.mpr (by decide))
      (mt c.map_adj_iff.mp (by decide)) (mt c.map_adj_iff.mp (by decide))
      (mt (hx.2 3).mp (by decide)) (mt (hx.2 4).mp (by decide))
      (mt c.map_adj_iff.mp (by decide))
  exact ((isInducedSubgraphFree_iff G specialF1Prime).mp hF1').false
    (specialF1PrimeEmbedding c' y₁ x'
      ((hy₁.2 4).mpr (.inl rfl)) ((hy₁.2 0).mpr (.inr (.inl rfl))) hy₁x
      (mt (hy₁.2 2).mp (by decide)) (mt (hy₁.2 3).mp (by decide))
      ((hx'.2 0).mpr (.inl rfl)) hadj.symm ((hx'.2 2).mpr (.inr rfl))
      (mt (hx'.2 3).mp (by decide)) (mt (hx'.2 4).mp (by decide)) hy₁x')

private lemma mem_f12_reduced_parts (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY2 : (setY c 2).Nonempty) (v : V) :
    v ∈ setA c 1 ∪ setY c 0 ∪ setY c 2 ∨
      v ∈ setZ c 0 ∨ v ∈ setZ c 2 ∨ v ∈ setX c 1 ∨
      v ∈ setA c 0 ∪ setB c 4 ∪ setT c ∪ {c 2} ∨
      v ∈ setA c 2 ∨ v ∈ setB c 2 ∨
      v = c 0 ∨ v = c 1 ∨ v = c 3 ∨ v = c 4 := by
  have hM1_0 := (lem_YZ_M1 hG c 0).resolve_left hY0.ne_empty
  have hM1_2 := (lem_YZ_M1 hG c 2).resolve_left hY2.ne_empty
  have hZ1 : setZ c 1 = ∅ := (lem_YZ_M2 hG c 1).resolve_right fun h ↦
    hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
  have hZ3 : setZ c 3 = ∅ := (lem_YZ_M2 hG c 3).resolve_right fun h ↦
    hY2.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_right))
  have hZ4 : setZ c 4 = ∅ := (lem_YZ_M2 hG c 4).resolve_right fun h ↦
    hY0.ne_empty (Set.subset_empty_iff.mp (h ▸ Set.subset_union_of_subset_left
      Set.subset_union_right _))
  obtain ⟨hY1, hY3, hY4⟩ := claim_F12_setY_empty hG hF1' c hY0 hY2
  obtain ⟨hA3, hA4⟩ := claim_F12_setA_empty hG c hY0 hY2
  rcases mem_cycleFive_partition hG c v with
      ⟨i, rfl⟩ | hAv | hBv | hXv | hYv | hZv | hTv
  · rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    exacts [.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),
      .inr (.inr (.inr (.inr (.inl (.inr rfl))))),
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))]
  · obtain ⟨i, hi⟩ := mem_unionA.mp hAv
    rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl (.inl (.inl (.inl hi)))))))
    · exact .inl (.inl (.inl hi))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hi)))))
    · rw [hA3] at hi; exact hi.elim
    · rw [hA4] at hi; exact hi.elim
  · obtain ⟨i, hi⟩ := mem_unionB.mp hBv
    fin_cases i
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_2 v (.inl (.inl (.inr hi)))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inl (.inl hi)))).elim
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hi))))))
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inl (.inr hi)))).elim
    · exact .inr (.inr (.inr (.inr (.inl (.inl (.inl (.inr hi)))))))
  · obtain ⟨i, hi⟩ := mem_unionX.mp hXv
    fin_cases i
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_2 v (.inr hi)).elim
    · exact .inr (.inr (.inr (.inl hi)))
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inl (.inr hi))).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_0 v (.inr hi)).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hM1_2 v (.inl (.inr hi))).elim
  · obtain ⟨i, hi⟩ := mem_unionY.mp hYv
    rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inr hi))
    · rw [hY1] at hi; exact hi.elim
    · exact .inl (.inr hi)
    · rw [hY3] at hi; exact hi.elim
    · rw [hY4] at hi; exact hi.elim
  · obtain ⟨i, hi⟩ := mem_unionZ.mp hZv
    rcases fin5_cases_f1 i with rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inl hi)
    · rw [hZ1] at hi; exact hi.elim
    · exact .inr (.inr (.inl hi))
    · rw [hZ3] at hi; exact hi.elim
    · rw [hZ4] at hi; exact hi.elim
  · exact .inr (.inr (.inr (.inr (.inl (.inl (.inr hTv))))))

private lemma isIndepSet_f12_A0B4Tc2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    G.IsIndepSet (setA c 0 ∪ setB c 4 ∪ setT c ∪ {c 2}) := by
  have hsub : G.IsIndepSet (setA c 0 ∪ setB c 4 ∪ setT c) :=
    indep_sub_f1 (ato_O3 hG c 4) fun x hx ↦ by
      rcases hx with (h | h) | h
      exacts [.inl (.inl (.inr h)), .inl (.inr h), .inr h]
  refine isIndepSet_union_of_areAnticomplete hsub (isIndepSet_singleton (c 2)) ?_
  rw [areAnticomplete_singleton_right]
  rintro u ((h | h) | h)
  exacts [mt (h.2 2).mp (by decide), mt (h.2 2).mp (by decide), h.2 2]

private lemma isIndepSet_f12_X1c1 (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    G.IsIndepSet (setX c 1 ∪ {c 1}) :=
  isIndepSet_union_of_areAnticomplete (claim_F12_isIndepSet_setX_one hG hF1' c hY0)
    (isIndepSet_singleton (c 1))
    (areAnticomplete_singleton_right.mpr fun x hx ↦ mt (hx.2 1).mp (by decide))

private lemma areAnticomplete_f12_X1c1_Z0 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (setX c 1 ∪ {c 1}) (setZ c 0) :=
  (areAnticomplete_union_right.mpr
    ⟨fun z hz x hx ↦ lem_YZ_M6_anticomplete hG c 0 hz (.inl (.inr hx)),
     areAnticomplete_singleton_right.mpr fun z hz ↦ mt (hz.2 1).mp (by decide)⟩).symm

private lemma areAnticomplete_f12_X1c1_Z2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (setX c 1 ∪ {c 1}) (setZ c 2) :=
  (areAnticomplete_union_right.mpr
    ⟨fun z hz x hx ↦ lem_YZ_M6_anticomplete hG c 2 hz (.inr hx),
     areAnticomplete_singleton_right.mpr fun z hz ↦ mt (hz.2 1).mp (by decide)⟩).symm

private lemma areAnticomplete_f12_Z0_Z2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (setZ c 0) (setZ c 2) :=
  fun z₀ hz₀ z₂ hz₂ ↦ lem_YZ_M6_anticomplete hG c 0 hz₀
    (.inl (.inl ⟨mem_unionZ.mpr ⟨2, hz₂⟩,
      Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hz₂⟩))

/-- In an `F₁'`-free `(P₂ + P₃, gem)`-free graph with `setY c 0` and `setY c 2` nonempty, if
`ω(G[Y₂]) < ω(G[Y₀])` and `ω(G[Z₂]) < ω(G[Z₀])`, then `χ(G) ≤ ω(G) + 1`. -/
theorem claim_F12_chromaticNumber_le_of_gt [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY2 : (setY c 2).Nonempty)
    (hq : (G.induce (setY c 2)).cliqueNum < (G.induce (setY c 0)).cliqueNum)
    (hq' : (G.induce (setZ c 2)).cliqueNum < (G.induce (setZ c 0)).cliqueNum) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  set q₀ := (G.induce (setY c 0)).cliqueNum
  set q₂ := (G.induce (setY c 2)).cliqueNum
  set q₀' := (G.induce (setZ c 0)).cliqueNum
  set q₂' := (G.induce (setZ c 2)).cliqueNum
  let U₁ := setA c 1 ∪ setY c 0 ∪ (setY c 2 ∪ {c 3})
  let U₂ := (setX c 1 ∪ {c 1}) ∪ setZ c 0 ∪ (setZ c 2 ∪ {c 4})
  let U₃ := setA c 0 ∪ setB c 4 ∪ setT c ∪ {c 2}
  let U₄ := setA c 2 ∪ setB c 2 ∪ {c 0}
  have hU1_le : (G.induce U₁).chromaticNumber ≤ (q₀ : ℕ∞) := by
    have h12 : AreAnticomplete G (setA c 1) (setY c 0) :=
      fun a ha y hy ↦ ato_O1 hG c 0 (.inl (.inl ha)) (.inr hy)
    have h13 : AreAnticomplete G (setA c 1) (setY c 2 ∪ {c 3}) :=
      areAnticomplete_union_right.mpr
        ⟨fun a ha y hy ↦ ato_O1 hG c 2 (.inl (.inr ha)) (.inr hy),
         areAnticomplete_singleton_right.mpr fun a ha ↦ mt (ha.2 3).mp (by decide)⟩
    have h23 : AreAnticomplete G (setY c 0) (setY c 2 ∪ {c 3}) :=
      areAnticomplete_union_right.mpr
        ⟨fun u hu v hv ↦ lem_YZ_M4 hG c 0 hu (.inl (.inl hv)),
         areAnticomplete_singleton_right.mpr fun u hu ↦ mt (hu.2 3).mp (by decide)⟩
    refine (chromaticNumber_induce_three_le_max_of_areAnticomplete h12 h13 h23).trans
      (max_le (max_le ?_ ?_) ?_)
    · exact (chromaticNumber_le_one_of_isIndepSet
        (indep_sub_f1 (ato_O3 hG c 1) fun _ h ↦ .inl (.inl (.inl h)))).trans
          (by exact_mod_cast (by omega : 1 ≤ q₀))
    · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setY hG c 0)]
    · calc (G.induce (setY c 2 ∪ {c 3})).chromaticNumber
          ≤ (G.induce (setY c 2)).chromaticNumber +
              (G.induce {c 3}).chromaticNumber := chromaticNumber_induce_union_le
        _ ≤ (q₂ : ℕ∞) + 1 := by
            rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setY hG c 2)]
            exact add_le_add le_rfl (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton _))
        _ ≤ (q₀ : ℕ∞) := by exact_mod_cast (show q₂ + 1 ≤ q₀ by omega)
  have hU2_le : (G.induce U₂).chromaticNumber ≤ (q₀' : ℕ∞) := by
    have h13 : AreAnticomplete G (setX c 1 ∪ {c 1}) (setZ c 2 ∪ {c 4}) :=
      areAnticomplete_union_right.mpr ⟨areAnticomplete_f12_X1c1_Z2 hG c,
        areAnticomplete_union_left.mpr
          ⟨areAnticomplete_singleton_right.mpr fun x hx ↦ mt (hx.2 4).mp (by decide),
           areAnticomplete_singleton_left.mpr fun _ hv ↦
            hv.symm ▸ mt c.map_adj_iff.mp (by decide)⟩⟩
    have h23 : AreAnticomplete G (setZ c 0) (setZ c 2 ∪ {c 4}) :=
      areAnticomplete_union_right.mpr ⟨areAnticomplete_f12_Z0_Z2 hG c,
        areAnticomplete_singleton_right.mpr fun z hz ↦ mt (hz.2 4).mp (by decide)⟩
    refine (chromaticNumber_induce_three_le_max_of_areAnticomplete
      (areAnticomplete_f12_X1c1_Z0 hG c) h13 h23).trans (max_le (max_le ?_ ?_) ?_)
    · exact (chromaticNumber_le_one_of_isIndepSet (isIndepSet_f12_X1c1 hG hF1' c hY0)).trans
        (by exact_mod_cast (by omega : 1 ≤ q₀'))
    · rw [(lem_per_L3 hG c 0).2.1]
    · calc (G.induce (setZ c 2 ∪ {c 4})).chromaticNumber
          ≤ (G.induce (setZ c 2)).chromaticNumber +
              (G.induce {c 4}).chromaticNumber := chromaticNumber_induce_union_le
        _ ≤ (q₂' : ℕ∞) + 1 := by
            rw [(lem_per_L3 hG c 2).2.1]
            exact add_le_add le_rfl (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton _))
        _ ≤ (q₀' : ℕ∞) := by exact_mod_cast (show q₂' + 1 ≤ q₀' by omega)
  have hind_U4 : G.IsIndepSet U₄ := by
    refine isIndepSet_union_of_areAnticomplete
      (indep_sub_f1 (ato_O3 hG c 2) fun x hx ↦
        hx.elim (fun h ↦ .inl (.inl (.inl h))) (fun h ↦ .inl (.inr h)))
      (isIndepSet_singleton (c 0)) ?_
    rw [areAnticomplete_singleton_right]
    rintro u (h | h) <;> exact mt (h.2 0).mp (by decide)
  have hcov : (Set.univ : Set V) ⊆ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
    intro v _
    rcases mem_f12_reduced_parts hG hF1' c hY0 hY2 v with
        ((ha1 | hy0) | hy2) | hz0 | hz2 | hx1 | hU3 | ha2 | hb2 | rfl | rfl | rfl | rfl
    exacts [.inl (.inl (.inl (.inl (.inl ha1)))),
      .inl (.inl (.inl (.inl (.inr hy0)))),
      .inl (.inl (.inl (.inr (.inl hy2)))),
      .inl (.inl (.inr (.inl (.inr hz0)))),
      .inl (.inl (.inr (.inr (.inl hz2)))),
      .inl (.inl (.inr (.inl (.inl (.inl hx1))))),
      .inl (.inr hU3),
      .inr (.inl (.inl ha2)),
      .inr (.inl (.inr hb2)),
      .inr (.inr rfl),
      .inl (.inl (.inr (.inl (.inl (.inr rfl))))),
      .inl (.inl (.inl (.inr (.inr rfl)))),
      .inl (.inl (.inr (.inr (.inr rfl))))]
  have hclq : q₀ + q₀' + 1 ≤ G.cliqueNum := by
    rcases (show q₀' = 1 ∨ 2 ≤ q₀' by omega) with h1 | h2
    · rw [h1]
      have hcomp : AreComplete G (setY c 0) {c 0, c 1} := by
        rintro y hy _ (rfl | rfl)
        exacts [(hy.2 0).mpr (.inr (.inl rfl)), (hy.2 1).mpr (.inr (.inr rfl))]
      have hadd := cliqueNum_induce_add_le_cliqueNum hcomp
      have hadj01 : G.Adj (c 0) (c 1) := c.map_adj_iff.mpr (by decide)
      rw [cliqueNum_induce_pair_of_adj hadj01] at hadd
      omega
    · have hbig := cliqueNum_induce_le_bigVerts_of_two_le h2
      have hR0_clq : (G.induce (setR c 0)).cliqueNum = q₀ + 1 := by
        rw [cliqueNum_induce_eq_ncard_of_isClique (isClique_setR hG c 0), setR_def]
        have hc0_not : c 0 ∉ setY c 0 := fun h ↦ h.1 ⟨0, rfl⟩
        rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hc0_not,
          ← cliqueNum_induce_eq_ncard_of_isClique (isClique_setY hG c 0)]
      have hadd := cliqueNum_induce_add_le_cliqueNum (areComplete_bigVerts_setZ_setR hG c 0)
      omega
  calc G.chromaticNumber
      ≤ (G.induce U₁).chromaticNumber + (G.induce U₂).chromaticNumber +
          (G.induce U₃).chromaticNumber + (G.induce U₄).chromaticNumber :=
        chromaticNumber_le_of_four_cover hcov
    _ ≤ (q₀ : ℕ∞) + (q₀' : ℕ∞) + 1 + 1 :=
        add_le_add
          (add_le_add (add_le_add hU1_le hU2_le)
            (chromaticNumber_le_one_of_isIndepSet (isIndepSet_f12_A0B4Tc2 hG c)))
          (chromaticNumber_le_one_of_isIndepSet hind_U4)
    _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
        exact_mod_cast (show q₀ + q₀' + 1 + 1 ≤ G.cliqueNum + 1 by omega)

/-- Clique-size bounds around `c` when `(q₂ ≤ q₀ ∨ q₂' ≤ q₀')` and `(q₀ ≤ q₂ ∨ q₀' ≤ q₂')`:
`G` contains a clique of size `max q₀ q₂ + max q₀' q₂' + 2`, and if both `setB c 2` and
`setB c 4` are nonempty then `G` also contains a clique of size `max q₀ q₂ + 3`. -/
theorem claim_F12_clique_size [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (h1 : (G.induce (setY c 0)).cliqueNum ≤ (G.induce (setY c 2)).cliqueNum ∨
      (G.induce (setZ c 0)).cliqueNum ≤ (G.induce (setZ c 2)).cliqueNum)
    (h2 : (G.induce (setY c 2)).cliqueNum ≤ (G.induce (setY c 0)).cliqueNum ∨
      (G.induce (setZ c 2)).cliqueNum ≤ (G.induce (setZ c 0)).cliqueNum) :
    (max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum +
      max (G.induce (setZ c 0)).cliqueNum (G.induce (setZ c 2)).cliqueNum + 2 ≤ G.cliqueNum) ∧
    ((setB c 2).Nonempty → (setB c 4).Nonempty →
      max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum + 3 ≤ G.cliqueNum) := by
  have hYZ : ∀ c' : cycleGraph 5 ↪g G,
      (G.induce (setY c' 0)).cliqueNum + (G.induce (setZ c' 2)).cliqueNum + 2 ≤ G.cliqueNum := by
    intro c'
    have hcomp1 : AreComplete G (setY c' 0) {c' 0, c' 4} := by
      rintro y hy _ (rfl | rfl)
      exacts [(hy.2 0).mpr (.inr (.inl rfl)), (hy.2 4).mpr (.inl rfl)]
    have hcomp2 : AreComplete G (setY c' 0 ∪ {c' 0, c' 4}) (setZ c' 2) := by
      refine areComplete_union_left.mpr ⟨(lem_YZ_M3 hG c' 0).2.mono_right
        (Set.subset_union_of_subset_left Set.subset_union_right _), ?_⟩
      rintro _ (rfl | rfl) z hz
      exacts [((hz.2 0).mpr (.inl rfl)).symm, ((hz.2 4).mpr (.inr (.inr rfl))).symm]
    have ha := cliqueNum_induce_add_le_of_areComplete hcomp1
    have hadj04 : G.Adj (c' 0) (c' 4) := c'.map_adj_iff.mpr (by decide)
    rw [cliqueNum_induce_pair_of_adj hadj04] at ha
    have hb := cliqueNum_induce_add_le_cliqueNum hcomp2
    omega
  have hYB : ∀ c' : cycleGraph 5 ↪g G, (setB c' 4).Nonempty →
      (G.induce (setY c' 0)).cliqueNum + 3 ≤ G.cliqueNum := by
    rintro c' ⟨b₄, hb₄⟩
    have hcomp_b4 : AreComplete G {c' 0, c' 4} {b₄} := by
      rw [areComplete_singleton_right]
      rintro _ (rfl | rfl)
      exacts [((hb₄.2 0).mpr (.inr rfl)).symm, ((hb₄.2 4).mpr (.inl rfl)).symm]
    have hcomp_Y0 : AreComplete G (setY c' 0) ({c' 0, c' 4} ∪ {b₄}) := by
      refine areComplete_union_right.mpr ⟨?_, areComplete_singleton_right.mpr fun y hy ↦
        (lem_YZ_M3 hG c' 0).2 hy (.inl (.inl (.inr hb₄)))⟩
      rintro y hy _ (rfl | rfl)
      exacts [(hy.2 0).mpr (.inr (.inl rfl)), (hy.2 4).mpr (.inl rfl)]
    have ha := cliqueNum_induce_add_le_of_areComplete hcomp_b4
    have hadj04 : G.Adj (c' 0) (c' 4) := c'.map_adj_iff.mpr (by decide)
    rw [cliqueNum_induce_pair_of_adj hadj04, cliqueNum_induce_singleton b₄] at ha
    have hb := cliqueNum_induce_add_le_cliqueNum hcomp_Y0
    omega
  let d := (c.comp (cycleFiveRotate 2).toEmbedding).comp cycleFiveReflect.toEmbedding
  have hdY0 : setY d 0 = setY c 2 := by
    rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; rfl
  have hdZ2 : setZ d 2 = setZ c 0 := by
    rw [setZ_comp_cycleFiveReflect, setZ_comp_cycleFiveRotate]; rfl
  have hdB4 : setB d 4 = setB c 2 := by
    rw [setB_comp_cycleFiveReflect, setB_comp_cycleFiveRotate]; rfl
  have hc1 := hYZ c
  have hc2 := hYZ d; rw [hdY0, hdZ2] at hc2
  refine ⟨by omega, fun hB2 hB4 ↦ ?_⟩
  have hb4_bound := hYB c hB4
  have hb2_bound := hYB d (hdB4 ▸ hB2); rw [hdY0] at hb2_bound
  omega

private lemma f12_color_AY [Finite V] (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) :
    (G.induce (setA c 1 ∪ setY c 0 ∪ setY c 2)).chromaticNumber ≤
      ((max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum : ℕ) : ℕ∞) := by
  have h1_le : 1 ≤ max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum :=
    (one_le_cliqueNum_induce_of_nonempty hY0).trans (le_max_left _ _)
  have h12 : AreAnticomplete G (setA c 1) (setY c 0) :=
    fun a ha y hy ↦ ato_O1 hG c 0 (.inl (.inl ha)) (.inr hy)
  have h13 : AreAnticomplete G (setA c 1) (setY c 2) :=
    fun a ha y hy ↦ ato_O1 hG c 2 (.inl (.inr ha)) (.inr hy)
  have h23 : AreAnticomplete G (setY c 0) (setY c 2) :=
    fun u hu v hv ↦ lem_YZ_M4 hG c 0 hu (.inl (.inl hv))
  refine (chromaticNumber_induce_three_le_max_of_areAnticomplete h12 h13 h23).trans
    (max_le (max_le ?_ ?_) ?_)
  · exact (chromaticNumber_le_one_of_isIndepSet
      (indep_sub_f1 (ato_O3 hG c 1) fun _ h ↦ .inl (.inl (.inl h)))).trans
        (by exact_mod_cast h1_le)
  · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setY hG c 0)]
    exact Nat.cast_le.mpr (le_max_left _ _)
  · rw [chromaticNumber_induce_eq_cliqueNum_of_isClique (isClique_setY hG c 2)]
    exact Nat.cast_le.mpr (le_max_right _ _)

private lemma f12_chromaticNumber_le_of_setB_two_empty [Finite V] (hG : IsP2P3GemFree G)
    (hF1' : G.IsInducedSubgraphFree specialF1Prime) (c : cycleGraph 5 ↪g G)
    (hY0 : (setY c 0).Nonempty) (hY2 : (setY c 2).Nonempty)
    (hclq2 : max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum +
      max (G.induce (setZ c 0)).cliqueNum (G.induce (setZ c 2)).cliqueNum + 2 ≤ G.cliqueNum)
    (hB2 : setB c 2 = ∅) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  set q := max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum
  set q' := max (G.induce (setZ c 0)).cliqueNum (G.induce (setZ c 2)).cliqueNum
  let S₁ := setA c 1 ∪ setY c 0 ∪ setY c 2
  let S₂ := setZ c 0 ∪ setZ c 2
  let S₃ := setX c 1 ∪ {c 1, c 4}
  let S₄ := setA c 0 ∪ setB c 4 ∪ setT c ∪ {c 2}
  let S₅ := setA c 2 ∪ {c 0, c 3}
  have hS2_le : (G.induce S₂).chromaticNumber ≤ (q' : ℕ∞) := by
    refine (chromaticNumber_induce_union_le_max_of_areAnticomplete
      (areAnticomplete_f12_Z0_Z2 hG c)).trans ?_
    rw [(lem_per_L3 hG c 0).2.1, (lem_per_L3 hG c 2).2.1]
    exact max_le (Nat.cast_le.mpr (le_max_left _ _)) (Nat.cast_le.mpr (le_max_right _ _))
  have hind_S3 : G.IsIndepSet S₃ := by
    refine isIndepSet_union_of_areAnticomplete (claim_F12_isIndepSet_setX_one hG hF1' c hY0)
      (isIndepSet_pair_nonadj c (by decide : ¬ (cycleGraph 5).Adj 1 4)) ?_
    rintro x hx _ (rfl | rfl)
    exacts [mt (hx.2 1).mp (by decide), mt (hx.2 4).mp (by decide)]
  have hind_S5 : G.IsIndepSet S₅ := by
    refine isIndepSet_union_of_areAnticomplete
      (indep_sub_f1 (ato_O3 hG c 2) fun _ h ↦ .inl (.inl (.inl h)))
      (isIndepSet_pair_nonadj c (by decide : ¬ (cycleGraph 5).Adj 0 3)) ?_
    rintro a ha _ (rfl | rfl)
    exacts [mt (ha.2 0).mp (by decide), mt (ha.2 3).mp (by decide)]
  have hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ := by
    intro v _
    rcases mem_f12_reduced_parts hG hF1' c hY0 hY2 v with
        hS1 | hz0 | hz2 | hx1 | hS4 | ha2 | hb2 | rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl (.inl hS1)))
    · exact .inl (.inl (.inl (.inr (.inl hz0))))
    · exact .inl (.inl (.inl (.inr (.inr hz2))))
    · exact .inl (.inl (.inr (.inl hx1)))
    · exact .inl (.inr hS4)
    · exact .inr (.inl ha2)
    · rw [hB2] at hb2; exact hb2.elim
    · exact .inr (.inr (.inl rfl))
    · exact .inl (.inl (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr rfl))
    · exact .inl (.inl (.inr (.inr (.inr rfl))))
  calc G.chromaticNumber
      ≤ (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
          (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber +
          (G.induce S₅).chromaticNumber := chromaticNumber_le_of_five_cover hcov
    _ ≤ (q : ℕ∞) + (q' : ℕ∞) + 1 + 1 + 1 :=
        add_le_add
          (add_le_add
            (add_le_add (add_le_add (f12_color_AY hG c hY0) hS2_le)
              (chromaticNumber_le_one_of_isIndepSet hind_S3))
            (chromaticNumber_le_one_of_isIndepSet (isIndepSet_f12_A0B4Tc2 hG c)))
          (chromaticNumber_le_one_of_isIndepSet hind_S5)
    _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
        exact_mod_cast (show q + q' + 1 + 1 + 1 ≤ G.cliqueNum + 1 by omega)

/-- Every finite `(P₂ + P₃, gem)`-free graph admitting an induced `F₁''` embedding either belongs
to class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1DoublePrime_embedding [Finite V]
    (hG : IsP2P3GemFree G) (e : specialF1DoublePrime ↪g G) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  by_cases hF1'_ex : Nonempty (specialF1Prime ↪g G)
  · exact inClassC_or_chromaticNumber_le_of_specialF1Prime hG hF1'_ex
  · right
    have hF1' : G.IsInducedSubgraphFree specialF1Prime :=
      (isInducedSubgraphFree_iff G specialF1Prime).mpr (not_nonempty_iff.mp hF1'_ex)
    obtain ⟨c, y₁, y₃, hne₁, hne₃, _, hy₁4, hy₁0, hy₁1, hny₁2, hny₁3,
      hny₃0, hy₃1, hy₃2, hy₃3, hny₃4, _⟩ := exists_of_specialF1DoublePrime_embedding e
    have hY0 : (setY c 0).Nonempty :=
      ⟨y₁, mem_setY_zero_of_adj hne₁ hy₁4 hy₁0 hy₁1 hny₁2 hny₁3⟩
    have hY2 : (setY c 2).Nonempty :=
      ⟨y₃, mem_setY_two_of_adj hne₃ hny₃0 hy₃1 hy₃2 hy₃3 hny₃4⟩
    let d := (c.comp (cycleFiveRotate 2).toEmbedding).comp cycleFiveReflect.toEmbedding
    have hdY0 : setY d 0 = setY c 2 := by
      rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; rfl
    have hdY2 : setY d 2 = setY c 0 := by
      rw [setY_comp_cycleFiveReflect, setY_comp_cycleFiveRotate]; rfl
    have hdZ0 : setZ d 0 = setZ c 2 := by
      rw [setZ_comp_cycleFiveReflect, setZ_comp_cycleFiveRotate]; rfl
    have hdZ2 : setZ d 2 = setZ c 0 := by
      rw [setZ_comp_cycleFiveReflect, setZ_comp_cycleFiveRotate]; rfl
    by_cases hgt1 : (G.induce (setY c 2)).cliqueNum < (G.induce (setY c 0)).cliqueNum ∧
        (G.induce (setZ c 2)).cliqueNum < (G.induce (setZ c 0)).cliqueNum
    · exact claim_F12_chromaticNumber_le_of_gt hG hF1' c hY0 hY2 hgt1.1 hgt1.2
    · by_cases hgt2 : (G.induce (setY c 0)).cliqueNum < (G.induce (setY c 2)).cliqueNum ∧
          (G.induce (setZ c 0)).cliqueNum < (G.induce (setZ c 2)).cliqueNum
      · exact claim_F12_chromaticNumber_le_of_gt hG hF1' d
          (hdY0 ▸ hY2) (hdY2 ▸ hY0)
          (by rw [hdY0, hdY2]; exact hgt2.1) (by rw [hdZ0, hdZ2]; exact hgt2.2)
      · have h1 : (G.induce (setY c 0)).cliqueNum ≤ (G.induce (setY c 2)).cliqueNum ∨
            (G.induce (setZ c 0)).cliqueNum ≤ (G.induce (setZ c 2)).cliqueNum := by omega
        have h2 : (G.induce (setY c 2)).cliqueNum ≤ (G.induce (setY c 0)).cliqueNum ∨
            (G.induce (setZ c 2)).cliqueNum ≤ (G.induce (setZ c 0)).cliqueNum := by omega
        obtain ⟨hclq2, hclqB⟩ := claim_F12_clique_size hG c h1 h2
        by_cases hB2 : (setB c 2).Nonempty
        · by_cases hB4 : (setB c 4).Nonempty
          · set q := max (G.induce (setY c 0)).cliqueNum (G.induce (setY c 2)).cliqueNum
            set q' := max (G.induce (setZ c 0)).cliqueNum (G.induce (setZ c 2)).cliqueNum
            let S₁ := setA c 1 ∪ setY c 0 ∪ setY c 2
            let S₂ := (setX c 1 ∪ {c 1}) ∪ setZ c 0 ∪ setZ c 2
            let S₃ := setA c 0 ∪ setB c 4 ∪ setT c ∪ {c 2}
            let S₄ := setA c 2 ∪ setB c 2 ∪ {c 4}
            let S₅ : Set V := {c 0, c 3}
            have hS2_le : (G.induce S₂).chromaticNumber ≤ ((max 1 q' : ℕ) : ℕ∞) := by
              refine (chromaticNumber_induce_three_le_max_of_areAnticomplete
                (areAnticomplete_f12_X1c1_Z0 hG c) (areAnticomplete_f12_X1c1_Z2 hG c)
                (areAnticomplete_f12_Z0_Z2 hG c)).trans (max_le (max_le ?_ ?_) ?_)
              · exact (chromaticNumber_le_one_of_isIndepSet
                  (isIndepSet_f12_X1c1 hG hF1' c hY0)).trans
                  (by exact_mod_cast (le_max_left 1 q'))
              · rw [(lem_per_L3 hG c 0).2.1]
                exact Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 1 q'))
              · rw [(lem_per_L3 hG c 2).2.1]
                exact Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 1 q'))
            have hind_S4 : G.IsIndepSet S₄ := by
              refine isIndepSet_union_of_areAnticomplete
                (indep_sub_f1 (ato_O3 hG c 2) fun x hx ↦
                  hx.elim (fun h ↦ .inl (.inl (.inl h))) (fun h ↦ .inl (.inr h)))
                (isIndepSet_singleton (c 4)) ?_
              rw [areAnticomplete_singleton_right]
              rintro u (h | h) <;> exact mt (h.2 4).mp (by decide)
            have hind_S5 : G.IsIndepSet S₅ :=
              isIndepSet_pair_nonadj c (by decide : ¬ (cycleGraph 5).Adj 0 3)
            have hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ := by
              intro v _
              rcases mem_f12_reduced_parts hG hF1' c hY0 hY2 v with
                  hS1 | hz0 | hz2 | hx1 | hS3 | ha2 | hb2 | rfl | rfl | rfl | rfl
              exacts [.inl (.inl (.inl (.inl hS1))),
                .inl (.inl (.inl (.inr (.inl (.inr hz0))))),
                .inl (.inl (.inl (.inr (.inr hz2)))),
                .inl (.inl (.inl (.inr (.inl (.inl (.inl hx1)))))),
                .inl (.inl (.inr hS3)),
                .inl (.inr (.inl (.inl ha2))),
                .inl (.inr (.inl (.inr hb2))),
                .inr (.inl rfl),
                .inl (.inl (.inl (.inr (.inl (.inl (.inr rfl)))))),
                .inr (.inr rfl),
                .inl (.inr (.inr rfl))]
            have hq3 := hclqB hB2 hB4
            calc G.chromaticNumber
                ≤ (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
                    (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber +
                    (G.induce S₅).chromaticNumber := chromaticNumber_le_of_five_cover hcov
              _ ≤ (q : ℕ∞) + ((max 1 q' : ℕ) : ℕ∞) + 1 + 1 + 1 :=
                  add_le_add
                    (add_le_add
                      (add_le_add (add_le_add (f12_color_AY hG c hY0) hS2_le)
                        (chromaticNumber_le_one_of_isIndepSet (isIndepSet_f12_A0B4Tc2 hG c)))
                      (chromaticNumber_le_one_of_isIndepSet hind_S4))
                    (chromaticNumber_le_one_of_isIndepSet hind_S5)
              _ ≤ (G.cliqueNum + 1 : ℕ∞) := by
                  exact_mod_cast (show q + max 1 q' + 1 + 1 + 1 ≤ G.cliqueNum + 1 by omega)
          · have hdB2 : setB d 2 = ∅ := by
              rw [setB_comp_cycleFiveReflect, setB_comp_cycleFiveRotate]
              exact Set.not_nonempty_iff_eq_empty.mp hB4
            have hclq2_d : max (G.induce (setY d 0)).cliqueNum (G.induce (setY d 2)).cliqueNum +
                max (G.induce (setZ d 0)).cliqueNum (G.induce (setZ d 2)).cliqueNum + 2 ≤
                G.cliqueNum := by
              rw [hdY0, hdY2, hdZ0, hdZ2, max_comm, max_comm (G.induce (setZ c 2)).cliqueNum]
              exact hclq2
            exact f12_chromaticNumber_le_of_setB_two_empty hG hF1' d
              (hdY0 ▸ hY2) (hdY2 ▸ hY0) hclq2_d hdB2
        · exact f12_chromaticNumber_le_of_setB_two_empty hG hF1' c hY0 hY2 hclq2
            (Set.not_nonempty_iff_eq_empty.mp hB2)

/-- Every finite `(P₂ + P₃, gem)`-free graph containing `F₁''` as an induced subgraph either belongs
to class `\mathcal{C}` or satisfies `χ(G) ≤ ω(G) + 1` (under standard Lean axioms). -/
theorem inClassC_or_chromaticNumber_le_of_specialF1DoublePrime [Finite V]
    (hG : IsP2P3GemFree G) (hF1'' : Nonempty (specialF1DoublePrime ↪g G)) :
    InClassC G ∨ G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨e⟩ := hF1''
  exact inClassC_or_chromaticNumber_le_of_specialF1DoublePrime_embedding hG e

end LemmaF12

end Papers.arxiv_2405_17819
