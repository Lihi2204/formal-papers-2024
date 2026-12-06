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

/-!
# Chromatic Bounds for Graphs Containing `F₂` or `F₃`

Chromatic number bounds `χ(G) ≤ ω(G) + 1` for `(P₂ + P₃, gem, F₁)`-free graphs containing an
induced `F₂` and `χ(G) ≤ 5 ≤ ω(G) + 1` for `(P₂ + P₃, gem, F₁, F₂)`-free graphs containing an
induced `F₃` from Arnab Char and T. Karthick, *An optimal chromatic bound for
($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`, Sections 4.2 and 4.3).

## Main declarations

- **Section 4.2 (`F₂`-containing graphs)**:
  `f2SetS`, `claim_F2_S_anticomplete`, `claim_F2_S_chromaticNumber`,
  `claim_F2_setX_complete_pair`, `claim_F2_setA_setB_empty`,
  `claim_F2_indep_setZ_and_setX`, `claim_F2_indep_setA_setB_setX`,
  `chromaticNumber_le_of_specialF2_embedding`, `chromaticNumber_le_of_specialF2`.
- **Section 4.3 (`F₃`-containing graphs)**:
  `claim_F3_setZ_two_or_three_empty`, `colorable_five_of_specialF3_embedding`,
  `colorable_five_and_four_le_cliqueNum_of_specialF3_embedding`,
  `chromaticNumber_le_five_and_cliqueNum_of_specialF3`,
  `chromaticNumber_le_of_specialF3`.

## Source correspondence

- **Section 4.2, Theorem `\ref{thm:F2}` (lines 678–735)**:
  - Claim 1 (`\label{F4-S-ac}`, lines 687–690): `claim_F2_S_anticomplete`.
  - Claim 2 (`\label{F4-S-col}`, lines 692–696): `claim_F2_S_chromaticNumber`.
  - Claim 3 (`\label{F4-X3Z1}`, lines 702–705): `claim_F2_setX_complete_pair`.
  - Claim 4 (`\label{F4-B15-A25}`, lines 708–711): `claim_F2_setA_setB_empty`.
  - Claim 5 (`\label{F4-Z4}`, lines 716–721): `claim_F2_indep_setZ_and_setX`.
  - Claim 6 (`\label{F4A3X3st}`, lines 727–730): `claim_F2_indep_setA_setB_setX`.
  - Theorem `\ref{thm:F2}`: `chromaticNumber_le_of_specialF2_embedding`,
    `chromaticNumber_le_of_specialF2`.
- **Section 4.3, Theorem `\ref{thm:F3}` (lines 742–763)**:
  - Claim 1 (`\label{F5-XiZi}`, lines 749–754): `isIndepSet_setZ_of_specialF2_free`
    (in `CycleFiveBounds.lean`).
  - Claim 2 (`\label{F5Z3Z4oneemp}`, lines 756–759): `claim_F3_setZ_two_or_three_empty`.
  - Theorem `\ref{thm:F3}`: `colorable_five_of_specialF3_embedding`,
    `colorable_five_and_four_le_cliqueNum_of_specialF3_embedding`,
    `chromaticNumber_le_five_and_cliqueNum_of_specialF3`,
    `chromaticNumber_le_of_specialF3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Shared Internal Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma not_p2p3_f (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃) (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hp).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

private lemma not_gem_f (hG : IsP2P3GemFree G) (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

private lemma fin5_cases_f (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma indep_sub_f {S T : Set V} (h : G.IsIndepSet T) (hST : S ⊆ T) : G.IsIndepSet S :=
  fun _ hu _ hv ↦ h (hST hu) (hST hv)

private lemma isIndepSet_pair_of_not_adj {u v : V} (h : ¬ G.Adj u v) :
    G.IsIndepSet ({u, v} : Set V) := by
  rintro x (rfl | rfl) y (rfl | rfl) hne
  exacts [absurd rfl hne, h, fun hadj ↦ h hadj.symm, absurd rfl hne]

private lemma mem_setZ_zero_of_adj {c : cycleGraph 5 ↪g G} {z : V}
    (hne : ∀ i : Fin 5, z ≠ c i)
    (hz0 : G.Adj z (c 0)) (hnz1 : ¬ G.Adj z (c 1)) (hz2 : G.Adj z (c 2))
    (hz3 : G.Adj z (c 3)) (hnz4 : ¬ G.Adj z (c 4)) :
    z ∈ setZ c 0 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  rcases fin5_cases_f j with rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true hz0 (by decide), iff_of_false hnz1 (by decide),
    iff_of_true hz2 (by decide), iff_of_true hz3 (by decide), iff_of_false hnz4 (by decide)]

private lemma mem_setB_two_of_adj {c : cycleGraph 5 ↪g G} {b : V}
    (hne : ∀ i : Fin 5, b ≠ c i)
    (hnb0 : ¬ G.Adj b (c 0)) (hnb1 : ¬ G.Adj b (c 1)) (hb2 : G.Adj b (c 2))
    (hb3 : G.Adj b (c 3)) (hnb4 : ¬ G.Adj b (c 4)) :
    b ∈ setB c 2 := by
  refine ⟨fun ⟨i, hi⟩ ↦ hne i hi.symm, fun j ↦ ?_⟩
  rcases fin5_cases_f j with rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false hnb0 (by decide), iff_of_false hnb1 (by decide),
    iff_of_true hb2 (by decide), iff_of_true hb3 (by decide), iff_of_false hnb4 (by decide)]

private lemma four_le_cliqueNum_of_four_clique [Finite V] {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h03 : G.Adj v₀ v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23 : G.Adj v₂ v₃) :
    4 ≤ G.cliqueNum := by
  classical
  let s : Finset V := {v₀, v₁, v₂, v₃}
  have hs_card : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23.ne]
    · simp [h12.ne, h13.ne]
    · simp [h01.ne, h02.ne, h03.ne]
  have hs_clq : G.IsClique (s : Set V) := by
    dsimp [s]
    rintro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact h01.symm | exact h02.symm | exact h03.symm
      | exact h12.symm | exact h13.symm | exact h23.symm
  exact hs_card ▸ hs_clq.card_le_cliqueNum

private lemma chromaticNumber_le_add_four_of_univ_subset {S₁ S₂ S₃ S₄ : Set V}
    (hcov : (Set.univ : Set V) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄) :
    G.chromaticNumber ≤ (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
      (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber := by
  calc G.chromaticNumber
      ≤ (G.induce (S₁ ∪ S₂ ∪ S₃)).chromaticNumber + (G.induce S₄).chromaticNumber :=
        chromaticNumber_le_add_of_univ_subset hcov
    _ ≤ ((G.induce (S₁ ∪ S₂)).chromaticNumber + (G.induce S₃).chromaticNumber) +
          (G.induce S₄).chromaticNumber :=
        add_le_add chromaticNumber_induce_union_le le_rfl
    _ ≤ (G.induce S₁).chromaticNumber + (G.induce S₂).chromaticNumber +
          (G.induce S₃).chromaticNumber + (G.induce S₄).chromaticNumber :=
        add_le_add (add_le_add chromaticNumber_induce_union_le le_rfl) le_rfl

private lemma chromaticNumber_induce_four_le_of_areAnticomplete {A B C D : Set V} {m : ℕ∞}
    (hAB : AreAnticomplete G A B) (hAC : AreAnticomplete G A C) (hAD : AreAnticomplete G A D)
    (hBC : AreAnticomplete G B C) (hBD : AreAnticomplete G B D) (hCD : AreAnticomplete G C D)
    (hA : (G.induce A).chromaticNumber ≤ m) (hB : (G.induce B).chromaticNumber ≤ m)
    (hC : (G.induce C).chromaticNumber ≤ m) (hD : (G.induce D).chromaticNumber ≤ m) :
    (G.induce (A ∪ B ∪ C ∪ D)).chromaticNumber ≤ m := by
  have hABC : AreAnticomplete G (A ∪ B) C := areAnticomplete_union_left.mpr ⟨hAC, hBC⟩
  have hABCD : AreAnticomplete G (A ∪ B ∪ C) D :=
    areAnticomplete_union_left.mpr ⟨areAnticomplete_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hABCD).trans (max_le ?_ hD)
  refine (chromaticNumber_induce_union_le_max_of_areAnticomplete hABC).trans (max_le ?_ hC)
  exact (chromaticNumber_induce_union_le_max_of_areAnticomplete hAB).trans (max_le hA hB)

end Helpers

/-! ### 2. Section 4.2: `(P₂ + P₃, gem, F₁)`-Free Graphs Containing `F₂` -/

section ContainsF2

variable {V : Type*} {G : SimpleGraph V}

/-- The auxiliary subset `S := X₂ ∪ X₅ ∪ Z₁ ∪ Z₃ ∪ Z₄` around an induced `C₅` (`Fin 5`-indexed as
`setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3`) used in the `F₂`-containing coloring
argument. -/
def f2SetS (c : cycleGraph 5 ↪g G) : Set V :=
  setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3

lemma f2SetS_def (c : cycleGraph 5 ↪g G) :
    f2SetS c = setX c 1 ∪ setX c 4 ∪ setZ c 0 ∪ setZ c 2 ∪ setZ c 3 := rfl

@[simp, grind =]
lemma mem_f2SetS {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ f2SetS c ↔
      u ∈ setX c 1 ∨ u ∈ setX c 4 ∨ u ∈ setZ c 0 ∨ u ∈ setZ c 2 ∨ u ∈ setZ c 3 := by
  simp only [f2SetS_def, Set.mem_union]
  tauto

@[simp]
lemma f2SetS_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    f2SetS (c.comp cycleFiveReflect.toEmbedding) = f2SetS c := by
  ext u
  simp only [mem_f2SetS, setX_comp_cycleFiveReflect, setZ_comp_cycleFiveReflect]
  change (u ∈ setX c 4 ∨ u ∈ setX c 1 ∨ u ∈ setZ c 0 ∨ u ∈ setZ c 3 ∨ u ∈ setZ c 2) ↔ _
  tauto

private lemma setB_and_setZ_empty_of_adj_setZ_zero (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) {z₁ z₂ : V}
    (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    setB c 1 = ∅ ∧ setB c 3 = ∅ ∧ setZ c 1 = ∅ ∧ setZ c 4 = ∅ := by
  have hM2 := (lem_YZ_M2 hG c 0).resolve_left (Set.Nonempty.ne_empty ⟨z₁, hz₁⟩)
  have hB1 : setB c 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hM2 x (.inl (.inl (.inl hx)))
  have hB3 : setB c 3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hM2 x (.inl (.inl (.inr hx)))
  have hZ1 : setZ c 1 = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact lem_YZ_M6_add_one hG c 0 ⟨z₁, hz₁⟩ ⟨u, hu⟩ (.inl hz₁) (.inl hz₂) hadj.ne hadj
  have hZ4 : setZ c 4 = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact lem_YZ_M6_sub_one hG c 0 ⟨z₁, hz₁⟩ ⟨u, hu⟩ (.inl hz₁) (.inl hz₂) hadj.ne hadj
  exact ⟨hB1, hB3, hZ1, hZ4⟩

private lemma areAnticomplete_setX_four_setZ_two (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) {z₁ z₂ : V}
    (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    AreAnticomplete G (setX c 4) (setZ c 2) := by
  intro x hx z₃ hz₃ hxz₃
  have hnz₁z₃ : ¬ G.Adj z₁ z₃ := lem_YZ_M6_anticomplete hG c 0 hz₁
    (.inl (.inl ⟨mem_unionZ.mpr ⟨2, hz₃⟩,
      Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hz₃⟩))
  have hnz₂z₃ : ¬ G.Adj z₂ z₃ := lem_YZ_M6_anticomplete hG c 0 hz₂
    (.inl (.inl ⟨mem_unionZ.mpr ⟨2, hz₃⟩,
      Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hz₃⟩))
  exact not_p2p3_f hG.1 z₁ z₂ x z₃ (c 4)
    (fun h ↦ hx.1 ⟨4, h.symm⟩) hadj
    hxz₃ ((hz₃.2 4).mpr (.inr (.inr rfl))) (mt (hx.2 4).mp (by decide))
    (lem_YZ_M6_anticomplete hG c 0 hz₁ (.inr hx)) hnz₁z₃ (mt (hz₁.2 4).mp (by decide))
    (lem_YZ_M6_anticomplete hG c 0 hz₂ (.inr hx)) hnz₂z₃ (mt (hz₂.2 4).mp (by decide))

/-- When `setZ c 0` contains an edge `z₁z₂`, the four sets `setX c 1 ∪ setX c 4`, `setZ c 0`,
`setZ c 2 ∪ {c 4}`, and `setZ c 3 ∪ {c 1}` are pairwise anticomplete. -/
theorem claim_F2_S_anticomplete (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 0) ∧
    AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 2 ∪ {c 4}) ∧
    AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 3 ∪ {c 1}) ∧
    AreAnticomplete G (setZ c 0) (setZ c 2 ∪ {c 4}) ∧
    AreAnticomplete G (setZ c 0) (setZ c 3 ∪ {c 1}) ∧
    AreAnticomplete G (setZ c 2 ∪ {c 4}) (setZ c 3 ∪ {c 1}) := by
  have hX4Z2 := areAnticomplete_setX_four_setZ_two hG c hz₁ hz₂ hadj
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hX1Z3 : AreAnticomplete G (setX c 1) (setZ c 3) := by
    have h := areAnticomplete_setX_four_setZ_two hG cR
      (by rw [setZ_comp_cycleFiveReflect]; exact hz₁)
      (by rw [setZ_comp_cycleFiveReflect]; exact hz₂) hadj
    rwa [setX_comp_cycleFiveReflect, setZ_comp_cycleFiveReflect] at h
  have h12 : AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 0) := by
    rintro u (hu | hu) v hv
    · exact (lem_YZ_M6_anticomplete hG c 0).symm (.inl (.inr hu)) hv
    · exact (lem_YZ_M6_anticomplete hG c 0).symm (.inr hu) hv
  have h13 : AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 2 ∪ {c 4}) := by
    rintro u (hu | hu) v (hv | rfl)
    · exact (lem_YZ_M6_anticomplete hG c 2).symm (.inr hu) hv
    · exact mt (hu.2 4).mp (by decide)
    · exact hX4Z2 hu hv
    · exact mt (hu.2 4).mp (by decide)
  have h14 : AreAnticomplete G (setX c 1 ∪ setX c 4) (setZ c 3 ∪ {c 1}) := by
    rintro u (hu | hu) v (hv | rfl)
    · exact hX1Z3 hu hv
    · exact mt (hu.2 1).mp (by decide)
    · exact (lem_YZ_M6_anticomplete hG c 3).symm (.inl (.inr hu)) hv
    · exact mt (hu.2 1).mp (by decide)
  have h23 : AreAnticomplete G (setZ c 0) (setZ c 2 ∪ {c 4}) := by
    rintro u hu v (hv | rfl)
    · exact lem_YZ_M6_anticomplete hG c 0 hu (.inl (.inl ⟨mem_unionZ.mpr ⟨2, hv⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hv⟩))
    · exact mt (hu.2 4).mp (by decide)
  have h24 : AreAnticomplete G (setZ c 0) (setZ c 3 ∪ {c 1}) := by
    rintro u hu v (hv | rfl)
    · exact lem_YZ_M6_anticomplete hG c 0 hu (.inl (.inl ⟨mem_unionZ.mpr ⟨3, hv⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (3 : Fin 5) ≠ 0)) hv⟩))
    · exact mt (hu.2 1).mp (by decide)
  have h34 : AreAnticomplete G (setZ c 2 ∪ {c 4}) (setZ c 3 ∪ {c 1}) := by
    rintro u (hu | rfl) v (hv | rfl)
    · exact lem_YZ_M6_anticomplete hG c 2 hu (.inl (.inl ⟨mem_unionZ.mpr ⟨3, hv⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (3 : Fin 5) ≠ 2)) hv⟩))
    · exact mt (hu.2 1).mp (by decide)
    · exact fun h ↦ mt (hv.2 4).mp (by decide) h.symm
    · exact mt c.map_adj_iff.mp (by decide)
  exact ⟨h12, h13, h14, h23, h24, h34⟩

/-- Chromatic bounds on `f2SetS c`, `f2SetS c ∪ {c 1}`, and `f2SetS c ∪ {c 4}` when `setZ c 0`
contains an edge `z₁z₂` and `G` is `(P₂ + P₃, gem, F₁)`-free. -/
theorem claim_F2_S_chromaticNumber [Finite V] (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    (2 : ℕ∞) ≤ (G.induce (f2SetS c)).chromaticNumber ∧
    (G.induce (f2SetS c)).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) ∧
    (G.IsIndepSet (setZ c 3) →
      (G.induce (f2SetS c ∪ {c 1})).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞)) ∧
    (G.IsIndepSet (setZ c 2) →
      (G.induce (f2SetS c ∪ {c 4})).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞)) := by
  have hclq4 : 4 ≤ G.cliqueNum := four_le_cliqueNum_of_four_clique hadj
    ((hz₁.2 2).mpr (.inr (.inr rfl))) ((hz₁.2 3).mpr (.inl rfl))
    ((hz₂.2 2).mpr (.inr (.inr rfl))) ((hz₂.2 3).mpr (.inl rfl))
    (c.map_adj_iff.mpr (by decide))
  have h2le : (2 : ℕ∞) ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨hac12, hac13, hac14, hac23, hac24, hac34⟩ :=
    claim_F2_S_anticomplete hG c hz₁ hz₂ hadj
  have hlow : (2 : ℕ∞) ≤ (G.induce (f2SetS c)).chromaticNumber := by
    classical
    have hz1S : z₁ ∈ f2SetS c := mem_f2SetS.mpr (.inr (.inr (.inl hz₁)))
    have hz2S : z₂ ∈ f2SetS c := mem_f2SetS.mpr (.inr (.inr (.inl hz₂)))
    let pair : Finset (f2SetS c) := {⟨z₁, hz1S⟩, ⟨z₂, hz2S⟩}
    have hpair_card : pair.card = 2 := Finset.card_pair (Subtype.coe_ne_coe.mp hadj.ne)
    have hpair_clq : (G.induce (f2SetS c)).IsClique (pair : Set (f2SetS c)) := by
      rintro x hx y hy hxy
      simp only [pair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl hxy, hadj, hadj.symm, absurd rfl hxy]
    calc (2 : ℕ∞) = (pair.card : ℕ∞) := by rw [hpair_card]; rfl
      _ ≤ ((G.induce (f2SetS c)).cliqueNum : ℕ∞) := Nat.cast_le.mpr hpair_clq.card_le_cliqueNum
      _ ≤ (G.induce (f2SetS c)).chromaticNumber :=
          (G.induce (f2SetS c)).cliqueNum_le_chromaticNumber
  have hX14 : (G.induce (setX c 1 ∪ setX c 4)).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := by
    calc (G.induce (setX c 1 ∪ setX c 4)).chromaticNumber
        ≤ (G.induce (setX c 1)).chromaticNumber + (G.induce (setX c 4)).chromaticNumber :=
          chromaticNumber_induce_union_le
      _ ≤ 1 + 1 := add_le_add
          (chromaticNumber_le_one_of_isIndepSet (lem_F3claim_isIndepSet_setX hF1 c 1))
          (chromaticNumber_le_one_of_isIndepSet (lem_F3claim_isIndepSet_setX hF1 c 4))
      _ = 2 := by norm_num
      _ ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := h2le
  have hZi : ∀ i : Fin 5,
      (G.induce (setZ c i)).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := fun i ↦ by
    obtain ⟨_, hce, _, hle⟩ := lem_per_L3 hG c i
    rw [hce]
    exact Nat.cast_le.mpr hle
  have hind_plus_singleton : ∀ (S : Set V) (v : V), G.IsIndepSet S →
      (G.induce (S ∪ {v})).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := fun S v hS ↦ by
    calc (G.induce (S ∪ {v})).chromaticNumber
        ≤ (G.induce S).chromaticNumber + (G.induce {v}).chromaticNumber :=
          chromaticNumber_induce_union_le
      _ ≤ 1 + 1 := add_le_add (chromaticNumber_le_one_of_isIndepSet hS)
          (chromaticNumber_le_one_of_isIndepSet (isIndepSet_singleton v))
      _ = 2 := by norm_num
      _ ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := h2le
  have hS_ub : (G.induce (f2SetS c)).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := by
    rw [f2SetS_def]
    exact chromaticNumber_induce_four_le_of_areAnticomplete hac12
      (hac13.mono_right Set.subset_union_left) (hac14.mono_right Set.subset_union_left)
      (hac23.mono_right Set.subset_union_left) (hac24.mono_right Set.subset_union_left)
      (hac34.mono Set.subset_union_left Set.subset_union_left) hX14 (hZi 0) (hZi 2) (hZi 3)
  have hSc1 : G.IsIndepSet (setZ c 3) →
      (G.induce (f2SetS c ∪ {c 1})).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := fun hZ3 ↦ by
    have heq : f2SetS c ∪ {c 1} =
        (setX c 1 ∪ setX c 4) ∪ setZ c 0 ∪ setZ c 2 ∪ (setZ c 3 ∪ {c 1}) := by
      ext u; simp only [Set.mem_union, mem_f2SetS]; tauto
    rw [heq]
    exact chromaticNumber_induce_four_le_of_areAnticomplete hac12
      (hac13.mono_right Set.subset_union_left) hac14
      (hac23.mono_right Set.subset_union_left) hac24
      (hac34.mono_left Set.subset_union_left)
      hX14 (hZi 0) (hZi 2) (hind_plus_singleton _ _ hZ3)
  have hSc4 : G.IsIndepSet (setZ c 2) →
      (G.induce (f2SetS c ∪ {c 4})).chromaticNumber ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) := fun hZ2 ↦ by
    have heq : f2SetS c ∪ {c 4} =
        (setX c 1 ∪ setX c 4) ∪ setZ c 0 ∪ setZ c 3 ∪ (setZ c 2 ∪ {c 4}) := by
      ext u; simp only [Set.mem_union, mem_f2SetS]; tauto
    rw [heq]
    exact chromaticNumber_induce_four_le_of_areAnticomplete hac12
      (hac14.mono_right Set.subset_union_left) hac13
      (hac24.mono_right Set.subset_union_left) hac23
      (hac34.symm.mono_left Set.subset_union_left)
      hX14 (hZi 0) (hZi 3) (hind_plus_singleton _ _ hZ2)
  exact ⟨hlow, hS_ub, hSc1, hSc4⟩

/-- In a `(P₂ + P₃, gem, F₁)`-free graph where `z₁, z₂ ∈ setZ c 0` are adjacent, both `setX c 2`
and `setX c 3` are complete to `{z₁, z₂}`. -/
theorem claim_F2_setX_complete_pair (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    AreComplete G (setX c 2) {z₁, z₂} ∧ AreComplete G (setX c 3) {z₁, z₂} := by
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ w₁ ∈ setZ c' 0, ∀ w₂ ∈ setZ c' 0,
      G.Adj w₁ w₂ → AreComplete G (setX c' 2) {w₁, w₂} := by
    intro c' w₁ hw₁ w₂ hw₂ hw12 x hx
    have hgem_imp : ∀ u₁ ∈ setZ c' 0, ∀ u₂ ∈ setZ c' 0, G.Adj u₁ u₂ →
        G.Adj x u₁ → G.Adj x u₂ := by
      intro u₁ hu₁ u₂ hu₂ hu12 hxu1
      by_contra hnxu2
      exact not_gem_f hG u₁ (c' 0) u₂ (c' 3) x
        (c'.injective.ne (by decide)) (fun h ↦ hx.1 ⟨0, h⟩)
        (fun h ↦ mt (hu₂.2 1).mp (by decide) (h ▸ (hx.2 1).mpr (.inl rfl)))
        ((hu₁.2 0).mpr (.inr (.inl rfl))) hu12 ((hu₁.2 3).mpr (.inl rfl)) hxu1.symm
        ((hu₂.2 0).mpr (.inr (.inl rfl))).symm ((hu₂.2 3).mpr (.inl rfl))
        ((hx.2 3).mpr (.inr rfl)).symm
        (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ mt (hx.2 0).mp (by decide) h.symm)
        (fun h ↦ hnxu2 h.symm)
    have hxw1 : G.Adj x w₁ := by
      by_contra hnxw1
      have hnxw2 : ¬ G.Adj x w₂ := fun hxw2 ↦ hnxw1 (hgem_imp w₂ hw₂ w₁ hw₁ hw12.symm hxw2)
      let c'' : cycleGraph 5 ↪g G :=
        cycleFiveEmbeddingOfVertices w₁ (c' 0) (c' 1) x (c' 3)
          ((hw₁.2 0).mpr (.inr (.inl rfl))) (c'.map_adj_iff.mpr (by decide))
          ((hx.2 1).mpr (.inl rfl)).symm ((hx.2 3).mpr (.inr rfl))
          ((hw₁.2 3).mpr (.inl rfl)).symm
          (mt (hw₁.2 1).mp (by decide)) (fun h ↦ hnxw1 h.symm)
          (fun h ↦ mt (hx.2 0).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
          (mt c'.map_adj_iff.mp (by decide))
      exact ((isInducedSubgraphFree_iff G specialF1).mp hF1).false
        (specialF1Embedding c'' w₂
          ((hw₂.2 3).mpr (.inl rfl)) hw12.symm ((hw₂.2 0).mpr (.inr (.inl rfl)))
          (mt (hw₂.2 1).mp (by decide)) (fun h ↦ hnxw2 h.symm))
    have hxw2 : G.Adj x w₂ := hgem_imp w₁ hw₁ w₂ hw₂ hw12 hxw1
    rintro v (rfl | rfl)
    exacts [hxw1, hxw2]
  refine ⟨half c z₁ hz₁ z₂ hz₂ hadj, ?_⟩
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hR := half cR z₁ (by rw [setZ_comp_cycleFiveReflect]; exact hz₁)
    z₂ (by rw [setZ_comp_cycleFiveReflect]; exact hz₂) hadj
  rwa [setX_comp_cycleFiveReflect] at hR

/-- When `z₁, z₂ ∈ setZ c 0` are adjacent in a `(P₂ + P₃, gem, F₁)`-free graph, nonemptiness of
`setX c 2` forces `setA c 4 ∪ setB c 4 = ∅`, and nonemptiness of `setX c 3` forces
`setA c 1 = ∅`. -/
theorem claim_F2_setA_setB_empty (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    ((setX c 2).Nonempty → setA c 4 ∪ setB c 4 = ∅) ∧
    ((setX c 3).Nonempty → setA c 1 = ∅) := by
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ w₁ ∈ setZ c' 0, ∀ w₂ ∈ setZ c' 0,
      G.Adj w₁ w₂ → (setX c' 2).Nonempty → setA c' 4 ∪ setB c' 4 = ∅ := by
    rintro c' w₁ hw₁ w₂ hw₂ hw12 ⟨x₃, hx₃⟩
    have hx₃w₁ : G.Adj x₃ w₁ :=
      (claim_F2_setX_complete_pair hG hF1 c' hw₁ hw₂ hw12).1 hx₃ (.inl rfl)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u (hu | hu)
    all_goals
      have hu_out : u ∉ Set.range c' := hu.1
      have hu4 : G.Adj u (c' 4) := by
        first | exact (hu.2 4).mpr rfl | exact (hu.2 4).mpr (.inl rfl)
      have hnu1 : ¬ G.Adj u (c' 1) := mt (hu.2 1).mp (by decide)
      have hnu2 : ¬ G.Adj u (c' 2) := mt (hu.2 2).mp (by decide)
      have hnu3 : ¬ G.Adj u (c' 3) := mt (hu.2 3).mp (by decide)
      have hux₃ : G.Adj u x₃ := by
        by_contra hnux₃
        exact not_p2p3_f hG.1 u (c' 4) x₃ (c' 1) (c' 2)
          (fun h ↦ hx₃.1 ⟨2, h.symm⟩) hu4
          ((hx₃.2 1).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide))
          (mt (hx₃.2 2).mp (by decide))
          hnux₃ hnu1 hnu2
          (fun h ↦ mt (hx₃.2 4).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
      have huw₁ : G.Adj u w₁ := by
        by_contra hnuw₁
        exact not_p2p3_f hG.1 u (c' 4) w₁ (c' 2) (c' 1)
          (fun h ↦ hw₁.1 ⟨1, h.symm⟩) hu4
          ((hw₁.2 2).mpr (.inr (.inr rfl))) (c'.map_adj_iff.mpr (by decide))
          (mt (hw₁.2 1).mp (by decide))
          hnuw₁ hnu2 hnu1
          (fun h ↦ mt (hw₁.2 4).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
      exact not_gem_f hG w₁ u x₃ (c' 3) (c' 2)
        (fun h ↦ hu_out ⟨3, h.symm⟩) (fun h ↦ hu_out ⟨2, h.symm⟩)
        (fun h ↦ hx₃.1 ⟨2, h.symm⟩)
        huw₁.symm hx₃w₁.symm ((hw₁.2 3).mpr (.inl rfl)) ((hw₁.2 2).mpr (.inr (.inr rfl)))
        hux₃ ((hx₃.2 3).mpr (.inr rfl)) (c'.map_adj_iff.mpr (by decide))
        hnu3 hnu2 (mt (hx₃.2 2).mp (by decide))
  refine ⟨half c z₁ hz₁ z₂ hz₂ hadj, fun hX3 ↦ ?_⟩
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hR := half cR z₁ (by rw [setZ_comp_cycleFiveReflect]; exact hz₁)
    z₂ (by rw [setZ_comp_cycleFiveReflect]; exact hz₂) hadj
    (by rw [setX_comp_cycleFiveReflect]; exact hX3)
  rw [setA_comp_cycleFiveReflect, setB_comp_cycleFiveReflect] at hR
  exact Set.subset_empty_iff.mp (hR ▸ Set.subset_union_left)

private lemma areAnticomplete_setA_one_union_setX_zero_setX_two (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂) :
    AreAnticomplete G (setA c 1 ∪ setX c 0) (setX c 2) := by
  have hcomp := (claim_F2_setX_complete_pair hG hF1 c hz₁ hz₂ hadj).1
  intro a ha b hb hab
  have ha_out : a ∉ Set.range c := ha.elim And.left And.left
  have ha1 : G.Adj a (c 1) :=
    ha.elim (fun h ↦ (h.2 1).mpr rfl) (fun h ↦ (h.2 1).mpr (.inr rfl))
  have hna2 : ¬ G.Adj a (c 2) :=
    ha.elim (fun h ↦ mt (h.2 2).mp (by decide)) (fun h ↦ mt (h.2 2).mp (by decide))
  have hna3 : ¬ G.Adj a (c 3) :=
    ha.elim (fun h ↦ mt (h.2 3).mp (by decide)) (fun h ↦ mt (h.2 3).mp (by decide))
  have hnot_z : ∀ z ∈ ({z₁, z₂} : Set V), ¬ G.Adj a z := by
    intro z hz haz
    have hz_mem : z ∈ setZ c 0 := by rcases hz with rfl | rfl <;> assumption
    exact not_gem_f hG z a b (c 3) (c 2)
      (fun h ↦ ha_out ⟨3, h.symm⟩) (fun h ↦ ha_out ⟨2, h.symm⟩) (fun h ↦ hb.1 ⟨2, h.symm⟩)
      haz.symm (hcomp hb hz).symm ((hz_mem.2 3).mpr (.inl rfl))
      ((hz_mem.2 2).mpr (.inr (.inr rfl)))
      hab ((hb.2 3).mpr (.inr rfl)) (c.map_adj_iff.mpr (by decide))
      hna3 hna2 (mt (hb.2 2).mp (by decide))
  have hnaz1 : ¬ G.Adj a z₁ := hnot_z z₁ (.inl rfl)
  have hnaz2 : ¬ G.Adj a z₂ := hnot_z z₂ (.inr rfl)
  rcases ha with haA | haX
  · exact not_p2p3_f hG.1 a (c 1) z₁ (c 3) (c 4)
      (fun h ↦ hz₁.1 ⟨4, h.symm⟩) ha1
      ((hz₁.2 3).mpr (.inl rfl)) (c.map_adj_iff.mpr (by decide)) (mt (hz₁.2 4).mp (by decide))
      hnaz1 hna3 (mt (haA.2 4).mp (by decide))
      (fun h ↦ mt (hz₁.2 1).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide)) (mt c.map_adj_iff.mp (by decide))
  · exact not_p2p3_f hG.1 z₁ z₂ (c 1) a (c 4)
      (c.injective.ne (by decide)) hadj
      ha1.symm ((haX.2 4).mpr (.inl rfl)) (mt c.map_adj_iff.mp (by decide))
      (mt (hz₁.2 1).mp (by decide)) (fun h ↦ hnaz1 h.symm) (mt (hz₁.2 4).mp (by decide))
      (mt (hz₂.2 1).mp (by decide)) (fun h ↦ hnaz2 h.symm) (mt (hz₂.2 4).mp (by decide))

/-- Stability of `setZ c 3`, `setA c 1 ∪ setX c 0 ∪ setX c 2 ∪ {c 0, c 2}`, and
`setX c 0 ∪ setX c 3 ∪ {c 0, c 3}` when `z₁, z₂ ∈ setZ c 0` are adjacent and `setX c 2` is
nonempty. -/
theorem claim_F2_indep_setZ_and_setX (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂)
    (hX2 : (setX c 2).Nonempty) :
    G.IsIndepSet (setZ c 3) ∧
    G.IsIndepSet (setA c 1 ∪ setX c 0 ∪ setX c 2 ∪ {c 0, c 2}) ∧
    G.IsIndepSet (setX c 0 ∪ setX c 3 ∪ {c 0, c 3}) := by
  obtain ⟨x₃, hx₃⟩ := hX2
  have hx₃z₁ : G.Adj x₃ z₁ :=
    (claim_F2_setX_complete_pair hG hF1 c hz₁ hz₂ hadj).1 hx₃ (.inl rfl)
  have hindZ3 : G.IsIndepSet (setZ c 3) := by
    intro u hu w hw _ huw
    have hnu_z1 : ¬ G.Adj u z₁ := lem_YZ_M6_anticomplete hG c 3 hu
      (.inl (.inl ⟨mem_unionZ.mpr ⟨0, hz₁⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (0 : Fin 5) ≠ 3)) hz₁⟩))
    have hnw_z1 : ¬ G.Adj w z₁ := lem_YZ_M6_anticomplete hG c 3 hw
      (.inl (.inl ⟨mem_unionZ.mpr ⟨0, hz₁⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (0 : Fin 5) ≠ 3)) hz₁⟩))
    exact not_p2p3_f hG.1 u w x₃ z₁ (c 2)
      (fun h ↦ hx₃.1 ⟨2, h.symm⟩) huw
      hx₃z₁ ((hz₁.2 2).mpr (.inr (.inr rfl))) (mt (hx₃.2 2).mp (by decide))
      (lem_YZ_M6_anticomplete hG c 3 hu (.inr hx₃)) hnu_z1 (mt (hu.2 2).mp (by decide))
      (lem_YZ_M6_anticomplete hG c 3 hw (.inr hx₃)) hnw_z1 (mt (hw.2 2).mp (by decide))
  have hanti_AX2 : AreAnticomplete G (setA c 1 ∪ setX c 0) (setX c 2) :=
    areAnticomplete_setA_one_union_setX_zero_setX_two hG hF1 c hz₁ hz₂ hadj
  have hanti_A1X0 : AreAnticomplete G (setA c 1) (setX c 0) := by
    intro r hr s hs hrs
    exact not_p2p3_f hG.1 r s x₃ (c 3) (c 2)
      (fun h ↦ hx₃.1 ⟨2, h.symm⟩) hrs
      ((hx₃.2 3).mpr (.inr rfl)) (c.map_adj_iff.mpr (by decide)) (mt (hx₃.2 2).mp (by decide))
      (hanti_AX2 (.inl hr) hx₃) (mt (hr.2 3).mp (by decide)) (mt (hr.2 2).mp (by decide))
      (hanti_AX2 (.inr hs) hx₃) (mt (hs.2 3).mp (by decide)) (mt (hs.2 2).mp (by decide))
  have hind2 : G.IsIndepSet (setA c 1 ∪ setX c 0 ∪ setX c 2 ∪ {c 0, c 2}) := by
    have hA1X0 : G.IsIndepSet (setA c 1 ∪ setX c 0) :=
      isIndepSet_union_of_areAnticomplete
        (indep_sub_f (ato_O3 hG c 1) fun _ h ↦ .inl (.inl (.inl h)))
        (lem_F3claim_isIndepSet_setX hF1 c 0) hanti_A1X0
    have hAX2 : G.IsIndepSet (setA c 1 ∪ setX c 0 ∪ setX c 2) :=
      isIndepSet_union_of_areAnticomplete hA1X0
        (lem_F3claim_isIndepSet_setX hF1 c 2) hanti_AX2
    refine isIndepSet_union_of_areAnticomplete hAX2
      (isIndepSet_pair_of_not_adj (mt c.map_adj_iff.mp (by decide))) ?_
    rintro u ((hu | hu) | hu) v (rfl | rfl)
    exacts [mt (hu.2 0).mp (by decide), mt (hu.2 2).mp (by decide),
      mt (hu.2 0).mp (by decide), mt (hu.2 2).mp (by decide),
      mt (hu.2 0).mp (by decide), mt (hu.2 2).mp (by decide)]
  have hind3 : G.IsIndepSet (setX c 0 ∪ setX c 3 ∪ {c 0, c 3}) := by
    let cR := c.comp cycleFiveReflect.toEmbedding
    have hanti_X0X3 : AreAnticomplete G (setX c 0) (setX c 3) := by
      have hR := areAnticomplete_setA_one_union_setX_zero_setX_two hG hF1 cR
        (by rw [setZ_comp_cycleFiveReflect]; exact hz₁)
        (by rw [setZ_comp_cycleFiveReflect]; exact hz₂) hadj
      rw [setX_comp_cycleFiveReflect, setX_comp_cycleFiveReflect] at hR
      exact hR.mono_left Set.subset_union_right
    have hX03 : G.IsIndepSet (setX c 0 ∪ setX c 3) :=
      isIndepSet_union_of_areAnticomplete
        (lem_F3claim_isIndepSet_setX hF1 c 0)
        (lem_F3claim_isIndepSet_setX hF1 c 3) hanti_X0X3
    refine isIndepSet_union_of_areAnticomplete hX03
      (isIndepSet_pair_of_not_adj (mt c.map_adj_iff.mp (by decide))) ?_
    rintro u (hu | hu) v (rfl | rfl)
    exacts [mt (hu.2 0).mp (by decide), mt (hu.2 3).mp (by decide),
      mt (hu.2 0).mp (by decide), mt (hu.2 3).mp (by decide)]
  exact ⟨hindZ3, hind2, hind3⟩

/-- Stability of `setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setX c 2 ∪ {c 4}` when `z₁, z₂ ∈ setZ c 0` are
adjacent and `setX c 3` is nonempty. -/
theorem claim_F2_indep_setA_setB_setX (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (c : cycleGraph 5 ↪g G)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂)
    (hX3 : (setX c 3).Nonempty) :
    G.IsIndepSet (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setX c 2 ∪ {c 4}) := by
  obtain ⟨x₄, hx₄⟩ := hX3
  obtain ⟨hcomp2, hcomp3⟩ := claim_F2_setX_complete_pair hG hF1 c hz₁ hz₂ hadj
  have hx₄z₁ : G.Adj x₄ z₁ := hcomp3 hx₄ (.inl rfl)
  have hanti_A3_X2 : AreAnticomplete G (setA c 3) (setX c 2) := by
    intro a ha b hb hab
    have hbz₁ : G.Adj b z₁ := hcomp2 hb (.inl rfl)
    have haz₁ : G.Adj a z₁ := by
      by_contra hnaz₁
      exact not_gem_f hG (c 3) a b z₁ (c 2)
        (fun h ↦ mt (ha.2 0).mp (by decide) (h ▸ (hz₁.2 0).mpr (.inr (.inl rfl))))
        (fun h ↦ ha.1 ⟨2, h.symm⟩) (fun h ↦ hb.1 ⟨2, h.symm⟩)
        ((ha.2 3).mpr rfl).symm ((hb.2 3).mpr (.inr rfl)).symm
        ((hz₁.2 3).mpr (.inl rfl)).symm (c.map_adj_iff.mpr (by decide))
        hab hbz₁ ((hz₁.2 2).mpr (.inr (.inr rfl)))
        hnaz₁ (mt (ha.2 2).mp (by decide)) (mt (hb.2 2).mp (by decide))
    have hnax₄ : ¬ G.Adj a x₄ :=
      (ato_O1 hG c 3).symm (.inl (.inl (.inl ha))) (.inr hx₄)
    exact not_gem_f hG z₁ a (c 3) (c 2) x₄
      (fun h ↦ ha.1 ⟨2, h.symm⟩)
      (fun h ↦ mt (hx₄.2 3).mp (by decide) (h ▸ (ha.2 3).mpr rfl))
      (fun h ↦ hx₄.1 ⟨3, h⟩)
      haz₁.symm ((hz₁.2 3).mpr (.inl rfl)) ((hz₁.2 2).mpr (.inr (.inr rfl))) hx₄z₁.symm
      ((ha.2 3).mpr rfl) (c.map_adj_iff.mpr (by decide)) ((hx₄.2 2).mpr (.inl rfl)).symm
      (mt (ha.2 2).mp (by decide)) hnax₄ (fun h ↦ mt (hx₄.2 3).mp (by decide) h.symm)
  have hanti_AB_X2 : AreAnticomplete G (setA c 2 ∪ setA c 3 ∪ setB c 2) (setX c 2) := by
    rintro u ((hu | hu) | hu) v hv
    · exact (ato_O1 hG c 2).symm (.inl (.inl (.inl hu))) (.inr hv)
    · exact hanti_A3_X2 hu hv
    · exact (ato_O1 hG c 2).symm (.inl (.inl (.inr hu))) (.inr hv)
  have hind_ABX : G.IsIndepSet (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setX c 2) :=
    isIndepSet_union_of_areAnticomplete
      (indep_sub_f (ato_O3 hG c 2) fun x hx ↦ by
        rcases hx with (hx | hx) | hx
        exacts [.inl (.inl (.inl hx)), .inl (.inl (.inr hx)), .inl (.inr hx)])
      (lem_F3claim_isIndepSet_setX hF1 c 2) hanti_AB_X2
  refine isIndepSet_union_of_areAnticomplete hind_ABX (isIndepSet_singleton (c 4)) ?_
  rw [areAnticomplete_singleton_right]
  rintro u (((hu | hu) | hu) | hu)
  exacts [mt (hu.2 4).mp (by decide), mt (hu.2 4).mp (by decide),
    mt (hu.2 4).mp (by decide), mt (hu.2 4).mp (by decide)]

private lemma chromaticNumber_le_of_adj_setZ_zero_and_setX_two_nonempty [Finite V]
    (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (c : cycleGraph 5 ↪g G) {z₁ z₂ : V}
    (hz₁ : z₁ ∈ setZ c 0) (hz₂ : z₂ ∈ setZ c 0) (hadj : G.Adj z₁ z₂)
    (hX2 : (setX c 2).Nonempty) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  have hclq4 : 4 ≤ G.cliqueNum := four_le_cliqueNum_of_four_clique hadj
    ((hz₁.2 2).mpr (.inr (.inr rfl))) ((hz₁.2 3).mpr (.inl rfl))
    ((hz₂.2 2).mpr (.inr (.inr rfl))) ((hz₂.2 3).mpr (.inl rfl))
    (c.map_adj_iff.mpr (by decide))
  obtain ⟨hB1, hB3, hZ1, hZ4⟩ := setB_and_setZ_empty_of_adj_setZ_zero hG c hz₁ hz₂ hadj
  have hY_emp := lem_F3claim_Y_empty hF1 c
  have hB0 : setB c 0 = ∅ := Set.subset_empty_iff.mp
    (((lem_F3claim_X_or_B_empty hG hF1 c 2).resolve_left hX2.ne_empty) ▸ Set.subset_union_left)
  obtain ⟨hAB4_imp, hA1_imp⟩ := claim_F2_setA_setB_empty hG hF1 c hz₁ hz₂ hadj
  have hAB4 := hAB4_imp hX2
  have hA4 : setA c 4 = ∅ := Set.subset_empty_iff.mp (hAB4 ▸ Set.subset_union_left)
  have hB4 : setB c 4 = ∅ := Set.subset_empty_iff.mp (hAB4 ▸ Set.subset_union_right)
  obtain ⟨hindZ3, hind_A1X02, hind_X03⟩ :=
    claim_F2_indep_setZ_and_setX hG hF1 c hz₁ hz₂ hadj hX2
  have hSc1 := (claim_F2_S_chromaticNumber hG hF1 c hz₁ hz₂ hadj).2.2.1 hindZ3
  by_cases hX3 : (setX c 3).Nonempty
  · have hA1 : setA c 1 = ∅ := hA1_imp hX3
    have hind_N3 := claim_F2_indep_setA_setB_setX hG hF1 c hz₁ hz₂ hadj hX3
    have hind_N4 : G.IsIndepSet (setA c 0 ∪ setT c ∪ {c 2}) := by
      refine isIndepSet_union_of_areAnticomplete
        (indep_sub_f (ato_O3 hG c 0) fun x hx ↦ hx.elim (fun h ↦ .inl (.inl (.inl h))) .inr)
        (isIndepSet_singleton (c 2)) ?_
      rw [areAnticomplete_singleton_right]
      rintro u (hu | hu)
      exacts [mt (hu.2 2).mp (by decide), hu.2 2]
    have hcov : (Set.univ : Set V) ⊆
        (f2SetS c ∪ {c 1}) ∪ (setX c 0 ∪ setX c 3 ∪ {c 0, c 3}) ∪
        (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setX c 2 ∪ {c 4}) ∪
        (setA c 0 ∪ setT c ∪ {c 2}) := by
      intro u _
      rcases mem_cycleFive_partition hG c u with
          ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
      · rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (.inl (.inr (.inr (.inl rfl)))),
          .inl (.inl (.inl (.inr rfl))),
          .inr (.inr rfl),
          .inl (.inl (.inr (.inr (.inr rfl)))),
          .inl (.inr (.inr rfl))]
      · obtain ⟨i, hi⟩ := mem_unionA.mp hAu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inl (.inl hi))
        · rw [hA1] at hi; exact hi.elim
        · exact .inl (.inr (.inl (.inl (.inl (.inl hi)))))
        · exact .inl (.inr (.inl (.inl (.inl (.inr hi)))))
        · rw [hA4] at hi; exact hi.elim
      · obtain ⟨i, hi⟩ := mem_unionB.mp hBu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · rw [hB0] at hi; exact hi.elim
        · rw [hB1] at hi; exact hi.elim
        · exact .inl (.inr (.inl (.inl (.inr hi))))
        · rw [hB3] at hi; exact hi.elim
        · rw [hB4] at hi; exact hi.elim
      · obtain ⟨i, hi⟩ := mem_unionX.mp hXu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (.inl (.inr (.inl (.inl hi)))),
          .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inl hi))))),
          .inl (.inr (.inl (.inr hi))),
          .inl (.inl (.inr (.inl (.inr hi)))),
          .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inl hi))))))]
      · rw [hY_emp] at hYu; exact hYu.elim
      · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inl hi)))))))
        · rw [hZ1] at hi; exact hi.elim
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inl hi))))))))
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inr hi))))))))
        · rw [hZ4] at hi; exact hi.elim
      · exact .inr (.inl (.inr hTu))
    calc G.chromaticNumber
        ≤ (G.induce (f2SetS c ∪ {c 1})).chromaticNumber +
          (G.induce (setX c 0 ∪ setX c 3 ∪ {c 0, c 3})).chromaticNumber +
          (G.induce (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setX c 2 ∪ {c 4})).chromaticNumber +
          (G.induce (setA c 0 ∪ setT c ∪ {c 2})).chromaticNumber :=
          chromaticNumber_le_add_four_of_univ_subset hcov
      _ ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) + 1 + 1 + 1 :=
          add_le_add (add_le_add (add_le_add hSc1
            (chromaticNumber_le_one_of_isIndepSet hind_X03))
            (chromaticNumber_le_one_of_isIndepSet hind_N3))
            (chromaticNumber_le_one_of_isIndepSet hind_N4)
      _ = (G.cliqueNum + 1 : ℕ∞) := by norm_cast; omega
  · have hX3_emp : setX c 3 = ∅ := Set.not_nonempty_iff_eq_empty.mp hX3
    have hind_M3 : G.IsIndepSet (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 4}) := by
      refine isIndepSet_union_of_areAnticomplete (ato_O3 hG c 2) (isIndepSet_singleton (c 4)) ?_
      rw [areAnticomplete_singleton_right]
      rintro u (((hu | hu) | hu) | hu)
      exacts [mt (hu.2 4).mp (by decide), mt (hu.2 4).mp (by decide),
        mt (hu.2 4).mp (by decide), hu.2 4]
    have hind_M4 : G.IsIndepSet (setA c 0 ∪ {c 3}) := by
      refine isIndepSet_union_of_areAnticomplete
        (indep_sub_f (ato_O3 hG c 0) fun _ h ↦ .inl (.inl (.inl h)))
        (isIndepSet_singleton (c 3)) ?_
      rw [areAnticomplete_singleton_right]
      exact fun u hu ↦ mt (hu.2 3).mp (by decide)
    have hcov : (Set.univ : Set V) ⊆
        (f2SetS c ∪ {c 1}) ∪ (setA c 1 ∪ setX c 0 ∪ setX c 2 ∪ {c 0, c 2}) ∪
        (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 4}) ∪
        (setA c 0 ∪ {c 3}) := by
      intro u _
      rcases mem_cycleFive_partition hG c u with
          ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
      · rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (.inl (.inr (.inr (.inl rfl)))),
          .inl (.inl (.inl (.inr rfl))),
          .inl (.inl (.inr (.inr (.inr rfl)))),
          .inr (.inr rfl),
          .inl (.inr (.inr rfl))]
      · obtain ⟨i, hi⟩ := mem_unionA.mp hAu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inl hi)
        · exact .inl (.inl (.inr (.inl (.inl (.inl hi)))))
        · exact .inl (.inr (.inl (.inl (.inl (.inl hi)))))
        · exact .inl (.inr (.inl (.inl (.inl (.inr hi)))))
        · rw [hA4] at hi; exact hi.elim
      · obtain ⟨i, hi⟩ := mem_unionB.mp hBu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · rw [hB0] at hi; exact hi.elim
        · rw [hB1] at hi; exact hi.elim
        · exact .inl (.inr (.inl (.inl (.inr hi))))
        · rw [hB3] at hi; exact hi.elim
        · rw [hB4] at hi; exact hi.elim
      · obtain ⟨i, hi⟩ := mem_unionX.mp hXu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inl (.inr (.inl (.inl (.inr hi)))))
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inl hi)))))
        · exact .inl (.inl (.inr (.inl (.inr hi))))
        · rw [hX3_emp] at hi; exact hi.elim
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inl hi))))))
      · rw [hY_emp] at hYu; exact hYu.elim
      · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inl hi)))))))
        · rw [hZ1] at hi; exact hi.elim
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inl hi))))))))
        · exact .inl (.inl (.inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inr hi))))))))
        · rw [hZ4] at hi; exact hi.elim
      · exact .inl (.inr (.inl (.inr hTu)))
    calc G.chromaticNumber
        ≤ (G.induce (f2SetS c ∪ {c 1})).chromaticNumber +
          (G.induce (setA c 1 ∪ setX c 0 ∪ setX c 2 ∪ {c 0, c 2})).chromaticNumber +
          (G.induce (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 4})).chromaticNumber +
          (G.induce (setA c 0 ∪ {c 3})).chromaticNumber :=
          chromaticNumber_le_add_four_of_univ_subset hcov
      _ ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) + 1 + 1 + 1 :=
          add_le_add (add_le_add (add_le_add hSc1
            (chromaticNumber_le_one_of_isIndepSet hind_A1X02))
            (chromaticNumber_le_one_of_isIndepSet hind_M3))
            (chromaticNumber_le_one_of_isIndepSet hind_M4)
      _ = (G.cliqueNum + 1 : ℕ∞) := by norm_cast; omega

/-- Every finite `(P₂ + P₃, gem, F₁)`-free graph admitting an induced `F₂` embedding satisfies
`χ(G) ≤ ω(G) + 1`. -/
theorem chromaticNumber_le_of_specialF2_embedding [Finite V] (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (e : specialF2 ↪g G) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨c, z₁, z₂, hne1, hne2, _, hz10, hnz11, hz12, hz13, hnz14,
    hz20, hnz21, hz22, hz23, hnz24, hadj⟩ := exists_of_specialF2_embedding e
  have hz₁ : z₁ ∈ setZ c 0 := mem_setZ_zero_of_adj hne1 hz10 hnz11 hz12 hz13 hnz14
  have hz₂ : z₂ ∈ setZ c 0 := mem_setZ_zero_of_adj hne2 hz20 hnz21 hz22 hz23 hnz24
  by_cases hX23 : (setX c 2 ∪ setX c 3).Nonempty
  · rcases hX23 with ⟨x, hx2 | hx3⟩
    · exact chromaticNumber_le_of_adj_setZ_zero_and_setX_two_nonempty hG hF1 c hz₁ hz₂ hadj
        ⟨x, hx2⟩
    · let cR := c.comp cycleFiveReflect.toEmbedding
      exact chromaticNumber_le_of_adj_setZ_zero_and_setX_two_nonempty hG hF1 cR
        (by rw [setZ_comp_cycleFiveReflect]; exact hz₁)
        (by rw [setZ_comp_cycleFiveReflect]; exact hz₂) hadj
        ⟨x, by rw [setX_comp_cycleFiveReflect]; exact hx3⟩
  · have hX2 : setX c 2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hX23 ⟨x, .inl hx⟩
    have hX3 : setX c 3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hX23 ⟨x, .inr hx⟩
    have hclq4 : 4 ≤ G.cliqueNum := four_le_cliqueNum_of_four_clique hadj hz12 hz13 hz22 hz23
      (c.map_adj_iff.mpr (by decide))
    obtain ⟨hB1, hB3, hZ1, hZ4⟩ := setB_and_setZ_empty_of_adj_setZ_zero hG c hz₁ hz₂ hadj
    have hY_emp := lem_F3claim_Y_empty hF1 c
    have hS_ub := (claim_F2_S_chromaticNumber hG hF1 c hz₁ hz₂ hadj).2.1
    have hL2 := lem_per_L2 hG c 0 (lem_F3claim_isIndepSet_setX hF1 c 0)
    have hsetL2 : setA c 0 ∪ setA c (0 + 1) ∪ setA c (0 - 1) ∪ setB c 0 ∪ setB c (0 - 1) ∪
        setX c 0 ∪ {c 0, c (0 + 2), c (0 - 2)} =
        setA c 0 ∪ setA c 1 ∪ setA c 4 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0 ∪ {c 0, c 2, c 3} := rfl
    rw [hsetL2] at hL2
    have hind_K3 : G.IsIndepSet (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 1, c 4}) := by
      refine isIndepSet_union_of_areAnticomplete (ato_O3 hG c 2)
        (isIndepSet_pair_of_not_adj (mt c.map_adj_iff.mp (by decide))) ?_
      rintro u (((hu | hu) | hu) | hu) v (rfl | rfl)
      exacts [mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
        mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
        mt (hu.2 1).mp (by decide), mt (hu.2 4).mp (by decide),
        hu.2 1, hu.2 4]
    have hcov : (Set.univ : Set V) ⊆
        f2SetS c ∪
        (setA c 0 ∪ setA c 1 ∪ setA c 4 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0 ∪ {c 0, c 2, c 3}) ∪
        (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 1, c 4}) := by
      intro u _
      rcases mem_cycleFive_partition hG c u with
          ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
      · rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (.inr (.inr (.inl rfl))),
          .inr (.inr (.inl rfl)),
          .inl (.inr (.inr (.inr (.inl rfl)))),
          .inl (.inr (.inr (.inr (.inr rfl)))),
          .inr (.inr (.inr rfl))]
      · obtain ⟨i, hi⟩ := mem_unionA.mp hAu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (.inr (.inl (.inl (.inl (.inl (.inl (.inl hi))))))),
          .inl (.inr (.inl (.inl (.inl (.inl (.inl (.inr hi))))))),
          .inr (.inl (.inl (.inl (.inl hi)))),
          .inr (.inl (.inl (.inl (.inr hi)))),
          .inl (.inr (.inl (.inl (.inl (.inl (.inr hi))))))]
      · obtain ⟨i, hi⟩ := mem_unionB.mp hBu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inr (.inl (.inl (.inl (.inr hi)))))
        · rw [hB1] at hi; exact hi.elim
        · exact .inr (.inl (.inl (.inr hi)))
        · rw [hB3] at hi; exact hi.elim
        · exact .inl (.inr (.inl (.inl (.inr hi))))
      · obtain ⟨i, hi⟩ := mem_unionX.mp hXu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inr (.inl (.inr hi)))
        · exact .inl (.inl (mem_f2SetS.mpr (.inl hi)))
        · rw [hX2] at hi; exact hi.elim
        · rw [hX3] at hi; exact hi.elim
        · exact .inl (.inl (mem_f2SetS.mpr (.inr (.inl hi))))
      · rw [hY_emp] at hYu; exact hYu.elim
      · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu
        rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inl hi)))))
        · rw [hZ1] at hi; exact hi.elim
        · exact .inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inl hi))))))
        · exact .inl (.inl (mem_f2SetS.mpr (.inr (.inr (.inr (.inr hi))))))
        · rw [hZ4] at hi; exact hi.elim
      · exact .inr (.inl (.inr hTu))
    calc G.chromaticNumber
        ≤ (G.induce (f2SetS c ∪
            (setA c 0 ∪ setA c 1 ∪ setA c 4 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0 ∪
              {c 0, c 2, c 3}))).chromaticNumber +
          (G.induce (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 1, c 4})).chromaticNumber :=
          chromaticNumber_le_add_of_univ_subset hcov
      _ ≤ (G.induce (f2SetS c)).chromaticNumber +
          (G.induce (setA c 0 ∪ setA c 1 ∪ setA c 4 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0 ∪
            {c 0, c 2, c 3})).chromaticNumber +
          (G.induce (setA c 2 ∪ setA c 3 ∪ setB c 2 ∪ setT c ∪ {c 1, c 4})).chromaticNumber :=
          add_le_add chromaticNumber_induce_union_le le_rfl
      _ ≤ ((G.cliqueNum - 2 : ℕ) : ℕ∞) + 2 + 1 :=
          add_le_add (add_le_add hS_ub hL2) (chromaticNumber_le_one_of_isIndepSet hind_K3)
      _ = (G.cliqueNum + 1 : ℕ∞) := by norm_cast; omega

/-- Every finite `(P₂ + P₃, gem, F₁)`-free graph containing `F₂` as an induced subgraph satisfies
`χ(G) ≤ ω(G) + 1`. -/
theorem chromaticNumber_le_of_specialF2 [Finite V] (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (hF2 : Nonempty (specialF2 ↪g G)) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨e⟩ := hF2
  exact chromaticNumber_le_of_specialF2_embedding hG hF1 e

end ContainsF2

/-! ### 3. Section 4.3: `(P₂ + P₃, gem, F₁, F₂)`-Free Graphs Containing `F₃` -/

section ContainsF3

variable {V : Type*} {G : SimpleGraph V}

/-- In a `(P₂ + P₃, gem)`-free graph around `c : cycleGraph 5 ↪g G`, if `setB c 2` is nonempty,
then at least one of `setZ c 2` and `setZ c 3` is empty. -/
theorem claim_F3_setZ_two_or_three_empty (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hB2 : (setB c 2).Nonempty) :
    setZ c 2 = ∅ ∨ setZ c 3 = ∅ := by
  obtain ⟨b, hb⟩ := hB2
  have hadj_b : ∀ c' : cycleGraph 5 ↪g G, b ∈ setB c' 2 → ∀ u ∈ setZ c' 2, G.Adj u b := by
    intro c' hb' u hu
    by_contra hnub
    exact not_p2p3_f hG.1 b (c' 3) u (c' 0) (c' 1)
      (fun h ↦ hu.1 ⟨1, h.symm⟩) ((hb'.2 3).mpr (.inr rfl))
      ((hu.2 0).mpr (.inl rfl)) (c'.map_adj_iff.mpr (by decide)) (mt (hu.2 1).mp (by decide))
      (fun h ↦ hnub h.symm) (mt (hb'.2 0).mp (by decide)) (mt (hb'.2 1).mp (by decide))
      (fun h ↦ mt (hu.2 3).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
  by_contra hne
  push Not at hne
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := hne
  have hub : G.Adj u b := hadj_b c hb u hu
  let cR := c.comp cycleFiveReflect.toEmbedding
  have hwb : G.Adj w b := hadj_b cR
    (by rw [setB_comp_cycleFiveReflect]; exact hb) w
    (by rw [setZ_comp_cycleFiveReflect]; exact hw)
  have hnuw : ¬ G.Adj u w := lem_YZ_M6_anticomplete hG c 2 hu
    (.inl (.inl ⟨mem_unionZ.mpr ⟨3, hw⟩,
      Set.disjoint_left.mp (disjoint_setZ (by decide : (3 : Fin 5) ≠ 2)) hw⟩))
  exact not_gem_f hG b u (c 2) (c 3) w
    (fun h ↦ hu.1 ⟨3, h.symm⟩)
    (fun h ↦ mt (hw.2 2).mp (by decide) (h ▸ (hu.2 2).mpr (.inr (.inl rfl))))
    (fun h ↦ hw.1 ⟨2, h⟩)
    hub.symm ((hb.2 2).mpr (.inl rfl)) ((hb.2 3).mpr (.inr rfl)) hwb.symm
    ((hu.2 2).mpr (.inr (.inl rfl))) (c.map_adj_iff.mpr (by decide))
    ((hw.2 3).mpr (.inr (.inl rfl))).symm
    (mt (hu.2 3).mp (by decide)) hnuw (fun h ↦ mt (hw.2 2).mp (by decide) h.symm)

private lemma colorable_five_of_setB_two_and_setZ_three_empty (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (hF2 : G.IsInducedSubgraphFree specialF2)
    (c : cycleGraph 5 ↪g G) (hB2 : (setB c 2).Nonempty) (hZ3 : setZ c 3 = ∅) :
    G.Colorable 5 := by
  have hO4 := (ato_O4 hG c 2).resolve_left hB2.ne_empty
  have hA1 : setA c 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨1, hx⟩,
      Set.disjoint_left.mp (disjoint_setA (by decide : (1 : Fin 5) ≠ 0)) hx⟩))
  have hA2 : setA c 2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨2, hx⟩,
      Set.disjoint_left.mp (disjoint_setA (by decide : (2 : Fin 5) ≠ 0)) hx⟩))
  have hA3 : setA c 3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨3, hx⟩,
      Set.disjoint_left.mp (disjoint_setA (by decide : (3 : Fin 5) ≠ 0)) hx⟩))
  have hA4 : setA c 4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inl ⟨mem_unionA.mpr ⟨4, hx⟩,
      Set.disjoint_left.mp (disjoint_setA (by decide : (4 : Fin 5) ≠ 0)) hx⟩))
  have hB1 : setB c 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inr hx)
  have hB3 : setB c 3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Set.eq_empty_iff_forall_notMem.mp hO4 x (.inl (.inr hx))
  obtain ⟨b, hb⟩ := hB2
  have hZ1 : setZ c 1 = ∅ := (lem_YZ_M2 hG c 1).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h b (.inl (.inl (.inl hb)))
  have hZ4 : setZ c 4 = ∅ := (lem_YZ_M2 hG c 4).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h b (.inl (.inl (.inr hb)))
  have hX1 : setX c 1 = ∅ := (lem_F3claim_X_or_B_empty hG hF1 c 1).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h b (.inr hb)
  have hX4 : setX c 4 = ∅ := (lem_F3claim_X_or_B_empty hG hF1 c 4).resolve_right fun h ↦
    Set.eq_empty_iff_forall_notMem.mp h b (.inl hb)
  have hY_emp := lem_F3claim_Y_empty hF1 c
  let I1 : Set V := setA c 0 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0 ∪ {c 3}
  let I2 : Set V := setX c 2 ∪ {c 2, c 4}
  let I3 : Set V := setX c 3 ∪ {c 0}
  let I4 : Set V := setB c 2 ∪ setT c
  let I5 : Set V := setZ c 0 ∪ setZ c 2 ∪ {c 1}
  have hind1 : G.IsIndepSet I1 := by
    have hA0B0B4 : G.IsIndepSet (setA c 0 ∪ setB c 0 ∪ setB c 4) := by
      rcases ato_O4 hG c 0 with hB0_emp | hrest
      · rw [hB0_emp, Set.union_empty]
        exact indep_sub_f (ato_O3 hG c 4) fun x hx ↦
          hx.elim (fun h ↦ .inl (.inl (.inr h))) (fun h ↦ .inl (.inr h))
      · have hB4_emp : setB c 4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          Set.eq_empty_iff_forall_notMem.mp hrest x (.inr hx)
        rw [hB4_emp, Set.union_empty]
        exact indep_sub_f (ato_O3 hG c 0) fun x hx ↦
          hx.elim (fun h ↦ .inl (.inl (.inl h))) (fun h ↦ .inl (.inr h))
    have hABX : G.IsIndepSet (setA c 0 ∪ setB c 0 ∪ setB c 4 ∪ setX c 0) := by
      refine isIndepSet_union_of_areAnticomplete hA0B0B4
        (lem_F3claim_isIndepSet_setX hF1 c 0) ?_
      rintro u ((hu | hu) | hu) v hv
      exacts [(ato_O1 hG c 0).symm (.inl (.inl (.inl hu))) (.inr hv),
        (ato_O1 hG c 0).symm (.inl (.inl (.inr hu))) (.inr hv),
        (ato_O1 hG c 0).symm (.inl (.inr hu)) (.inr hv)]
    refine isIndepSet_union_of_areAnticomplete hABX (isIndepSet_singleton (c 3)) ?_
    rw [areAnticomplete_singleton_right]
    rintro u (((hu | hu) | hu) | hu)
    exacts [mt (hu.2 3).mp (by decide), mt (hu.2 3).mp (by decide),
      mt (hu.2 3).mp (by decide), mt (hu.2 3).mp (by decide)]
  have hind2 : G.IsIndepSet I2 := by
    refine isIndepSet_union_of_areAnticomplete
      (lem_F3claim_isIndepSet_setX hF1 c 2)
      (isIndepSet_pair_of_not_adj (mt c.map_adj_iff.mp (by decide))) ?_
    rintro u hu v (rfl | rfl)
    exacts [mt (hu.2 2).mp (by decide), mt (hu.2 4).mp (by decide)]
  have hind3 : G.IsIndepSet I3 := by
    refine isIndepSet_union_of_areAnticomplete
      (lem_F3claim_isIndepSet_setX hF1 c 3) (isIndepSet_singleton (c 0)) ?_
    rw [areAnticomplete_singleton_right]
    exact fun u hu ↦ mt (hu.2 0).mp (by decide)
  have hind4 : G.IsIndepSet I4 :=
    indep_sub_f (ato_O3 hG c 2) fun x hx ↦ hx.elim (fun h ↦ .inl (.inr h)) .inr
  have hind5 : G.IsIndepSet I5 := by
    have hZ02 : G.IsIndepSet (setZ c 0 ∪ setZ c 2) :=
      isIndepSet_union_of_areAnticomplete
        (isIndepSet_setZ_of_specialF2_free hF2 c 0)
        (isIndepSet_setZ_of_specialF2_free hF2 c 2)
        (fun u hu v hv ↦ lem_YZ_M6_anticomplete hG c 0 hu
          (.inl (.inl ⟨mem_unionZ.mpr ⟨2, hv⟩,
            Set.disjoint_left.mp (disjoint_setZ (by decide : (2 : Fin 5) ≠ 0)) hv⟩)))
    refine isIndepSet_union_of_areAnticomplete hZ02 (isIndepSet_singleton (c 1)) ?_
    rw [areAnticomplete_singleton_right]
    rintro u (hu | hu)
    exacts [mt (hu.2 1).mp (by decide), mt (hu.2 1).mp (by decide)]
  have hcov : ∀ u : V, u ∈ I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5 := fun u ↦ by
    rcases mem_cycleFive_partition hG c u with
        ⟨i, rfl⟩ | hAu | hBu | hXu | hYu | hZu | hTu
    · rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (.inl (.inr (.inr rfl))),
        .inr (.inr rfl),
        .inl (.inl (.inl (.inr (.inr (.inl rfl))))),
        .inl (.inl (.inl (.inl (.inr rfl)))),
        .inl (.inl (.inl (.inr (.inr (.inr rfl)))))]
    · obtain ⟨i, hi⟩ := mem_unionA.mp hAu
      rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hi)))))))
      · rw [hA1] at hi; exact hi.elim
      · rw [hA2] at hi; exact hi.elim
      · rw [hA3] at hi; exact hi.elim
      · rw [hA4] at hi; exact hi.elim
    · obtain ⟨i, hi⟩ := mem_unionB.mp hBu
      rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hi)))))))
      · rw [hB1] at hi; exact hi.elim
      · exact .inl (.inr (.inl hi))
      · rw [hB3] at hi; exact hi.elim
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hi))))))
    · obtain ⟨i, hi⟩ := mem_unionX.mp hXu
      rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inl (.inl (.inr hi)))))
      · rw [hX1] at hi; exact hi.elim
      · exact .inl (.inl (.inl (.inr (.inl hi))))
      · exact .inl (.inl (.inr (.inl hi)))
      · rw [hX4] at hi; exact hi.elim
    · rw [hY_emp] at hYu; exact hYu.elim
    · obtain ⟨i, hi⟩ := mem_unionZ.mp hZu
      rcases fin5_cases_f i with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl (.inl hi))
      · rw [hZ1] at hi; exact hi.elim
      · exact .inr (.inl (.inr hi))
      · rw [hZ3] at hi; exact hi.elim
      · rw [hZ4] at hi; exact hi.elim
    · exact .inl (.inr (.inr hTu))
  have hcol5 : (G.induce (I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5)).Colorable 5 :=
    colorable_induce_union_add
      (colorable_induce_union_add
        (colorable_induce_union_add
          (colorable_induce_union_add
            (colorable_one_of_isIndepSet hind1)
            (colorable_one_of_isIndepSet hind2))
          (colorable_one_of_isIndepSet hind3))
        (colorable_one_of_isIndepSet hind4))
      (colorable_one_of_isIndepSet hind5)
  exact hcol5.of_hom ⟨fun x ↦ ⟨x, hcov x⟩, id⟩

/-- Every `(P₂ + P₃, gem, F₁, F₂)`-free graph admitting an induced `F₃` embedding is
`5`-colorable. -/
theorem colorable_five_of_specialF3_embedding (hG : IsP2P3GemFree G)
    (hF1 : G.IsInducedSubgraphFree specialF1) (hF2 : G.IsInducedSubgraphFree specialF2)
    (e : specialF3 ↪g G) :
    G.Colorable 5 := by
  obtain ⟨c, _, b, _, hneb, _, _, _, _, _, _, hnb0, hnb1, hb2, hb3, hnb4, _⟩ :=
    exists_of_specialF3_embedding e
  have hb : b ∈ setB c 2 := mem_setB_two_of_adj hneb hnb0 hnb1 hb2 hb3 hnb4
  rcases claim_F3_setZ_two_or_three_empty hG c ⟨b, hb⟩ with hZ2 | hZ3
  · let cR := c.comp cycleFiveReflect.toEmbedding
    exact colorable_five_of_setB_two_and_setZ_three_empty hG hF1 hF2 cR
      ⟨b, by rw [setB_comp_cycleFiveReflect]; exact hb⟩
      (by rw [setZ_comp_cycleFiveReflect]; exact hZ2)
  · exact colorable_five_of_setB_two_and_setZ_three_empty hG hF1 hF2 c ⟨b, hb⟩ hZ3

/-- Every finite `(P₂ + P₃, gem, F₁, F₂)`-free graph admitting an induced `F₃` embedding is
`5`-colorable and has clique number `ω(G) ≥ 4`. -/
theorem colorable_five_and_four_le_cliqueNum_of_specialF3_embedding [Finite V]
    (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2) (e : specialF3 ↪g G) :
    G.Colorable 5 ∧ 4 ≤ G.cliqueNum := by
  obtain ⟨c, z, b, _, _, _, _, _, hz2, hz3, _, _, _, hb2, hb3, _, hzb⟩ :=
    exists_of_specialF3_embedding e
  exact ⟨colorable_five_of_specialF3_embedding hG hF1 hF2 e,
    four_le_cliqueNum_of_four_clique hzb hz2 hz3 hb2 hb3 (c.map_adj_iff.mpr (by decide))⟩

/-- Every finite `(P₂ + P₃, gem, F₁, F₂)`-free graph containing `F₃` as an induced subgraph
satisfies `χ(G) ≤ 5 ≤ ω(G) + 1`. -/
theorem chromaticNumber_le_five_and_cliqueNum_of_specialF3 [Finite V]
    (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2) (hF3 : Nonempty (specialF3 ↪g G)) :
    G.chromaticNumber ≤ 5 ∧ (5 : ℕ∞) ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨e⟩ := hF3
  obtain ⟨hcol, hclq⟩ := colorable_five_and_four_le_cliqueNum_of_specialF3_embedding hG hF1 hF2 e
  refine ⟨by simpa using hcol.chromaticNumber_le, ?_⟩
  norm_cast
  omega

/-- Every finite `(P₂ + P₃, gem, F₁, F₂)`-free graph containing `F₃` as an induced subgraph
satisfies `χ(G) ≤ ω(G) + 1`. -/
theorem chromaticNumber_le_of_specialF3 [Finite V]
    (hG : IsP2P3GemFree G) (hF1 : G.IsInducedSubgraphFree specialF1)
    (hF2 : G.IsInducedSubgraphFree specialF2) (hF3 : Nonempty (specialF3 ↪g G)) :
    G.chromaticNumber ≤ (G.cliqueNum + 1 : ℕ∞) := by
  obtain ⟨h1, h2⟩ := chromaticNumber_le_five_and_cliqueNum_of_specialF3 hG hF1 hF2 hF3
  exact h1.trans h2

end ContainsF3

end Papers.arxiv_2405_17819
