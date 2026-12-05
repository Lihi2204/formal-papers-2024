module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase12
public import Papers.arxiv_2406_17820.ConstrainedCase2c
public import Papers.arxiv_2406_17820.ConstrainedCase31
public import Papers.arxiv_2406_17820.ConstrainedCase32

import Mathlib.Tactic.Linarith

/-!
# Spectral Condition Implying Doubly Chorded Cycles with Constraints (Theorem 1.2)

This module assembles Section 4 of Xu and Zhou (`arXiv:2406.17820`, lines 613–1074) and Section 5
lines 1382–1384 to prove Theorem 1.2 (`\label{double2}`, `\eqref{FFF}`), its 5-vertex
`(K₁ ∨ P₄)`-free corollary, and joint non-vacuity witnesses across all four extremal regimes
(`n ∈ {3, 5, 6, 10}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `adjSpectralRadius_le_dcc1SpectralBound_of_not_hasDCC1`: **Theorem 1.2**,
  proving `G.adjSpectralRadius ≤ dcc1SpectralBound (Fintype.card V)` and equality iff
  `IsDCC1ExtremalGraph G` (`\eqref{FFF}`) for every nonempty finite `DCC₁`-free graph `G`.
* `adjSpectralRadius_le_graphF1_of_card_five_fanFourGraph_free`: **Section 5 corollary**
  (`main.tex:1382–1384`) for 5-vertex `(K₁ ∨ P₄)`-free graphs.
* `exists_not_hasDCC1_eq_dcc1SpectralBound_branches`: joint non-vacuity witnesses at
  `n ∈ {3, 5, 6, 10}` covering every piecewise branch of Theorem 1.2.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Connectedness Helpers, Equality Direction, and Five-or-More Reduction -/

section Helpers

private lemma connected_graphK11_main {n : ℕ} : (graphK11 n).Connected := by
  have _ : Nonempty (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) := ⟨⟨0, ⟨0, by simp⟩⟩⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, ⟨0, by simp⟩⟩, fun ⟨i, xi⟩ ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0
    have hxi : xi = ⟨0, by simp⟩ := Fin.ext (by have := xi.isLt; simp at this; omega)
    subst hxi; exact Reachable.refl _
  · exact Adj.reachable (graphK11_adj.mpr (Ne.symm h0))

private lemma connected_graphK3_main {n : ℕ} (hn : 4 ≤ n) : (graphK3 n).Connected := by
  have _ : Nonempty (Fin 3 ⊕ Fin (n - 3)) := ⟨Sum.inl 0⟩
  let j0 : Fin (n - 3) := ⟨0, by omega⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨Sum.inl 0, fun z ↦ ?_⟩
  rcases z with i | j
  · exact (Adj.reachable (by simp : (graphK3 n).Adj (Sum.inl 0) (Sum.inr j0))).trans
      (Adj.reachable (by simp : (graphK3 n).Adj (Sum.inr j0) (Sum.inl i)))
  · exact Adj.reachable (by simp : (graphK3 n).Adj (Sum.inl 0) (Sum.inr j))

private lemma adjSpectralRadius_eq_dcc1SpectralBound_of_isDCC1ExtremalGraph
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsDCC1ExtremalGraph G) :
    G.adjSpectralRadius = dcc1SpectralBound (Fintype.card V) := by
  rw [isDCC1ExtremalGraph_def] at hExt
  split_ifs at hExt with h4 h5 h9
  · exact (adjSpectralRadius_le_dcc1SpectralBound_of_card_le_four h4).2.mpr hExt
  · obtain ⟨iso⟩ := hExt
    rw [h5, dcc1SpectralBound_five]
    exact iso.adjSpectralRadius_eq
  · obtain ⟨iso⟩ := hExt
    rw [dcc1SpectralBound_of_six_le_le_nine (by omega) h9, ← dccSpectralBound_def,
      ← adjSpectralRadius_graphK11 (by omega)]
    exact iso.adjSpectralRadius_eq
  · obtain ⟨iso⟩ := hExt
    rw [dcc1SpectralBound_of_ten_le (by omega), ← adjSpectralRadius_graphK3_of_three_le (by omega)]
    exact iso.adjSpectralRadius_eq

private lemma exists_not_hasDCC1_eq_dcc1SpectralBound_on (V : Type*) [Fintype V]
    (h5 : 5 ≤ Fintype.card V) :
    ∃ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H ∧ @SimpleGraph.adjSpectralRadius V _ H dH =
        dcc1SpectralBound (Fintype.card V) := by
  classical
  by_cases h5eq : Fintype.card V = 5
  · let e : (Fin 2 ⊕ {y : Fin 4 // y ≠ 0}) ≃ V :=
      (Fintype.equivFinOfCardEq (by rw [h5eq]; decide)).trans (Fintype.equivFin V).symm
    let K : SimpleGraph V := graphF1.map e.toEmbedding
    have hK_iso : K ≃g graphF1 := (Iso.map e graphF1).symm
    refine ⟨K, inferInstance, fun h ↦ not_hasDCC1_graphF1 ((Iso.hasDCC1_iff hK_iso).mp h), ?_⟩
    rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ hK_iso, h5eq, dcc1SpectralBound_five]
  · by_cases h9 : Fintype.card V ≤ 9
    · let e : (Σ i : Fin 3, Fin (![1, 1, Fintype.card V - 2] i)) ≃ V :=
        (Fintype.equivFinOfCardEq (card_graphK11_vertex (by omega))).trans
          (Fintype.equivFin V).symm
      let K : SimpleGraph V := (graphK11 (Fintype.card V)).map e.toEmbedding
      have hK_iso : K ≃g graphK11 (Fintype.card V) := (Iso.map e (graphK11 (Fintype.card V))).symm
      refine ⟨K, inferInstance, fun h ↦
        not_hasDCC1_graphK11 _ ((Iso.hasDCC1_iff hK_iso).mp h), ?_⟩
      rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ hK_iso,
        adjSpectralRadius_graphK11 (by omega), dccSpectralBound_def,
        dcc1SpectralBound_of_six_le_le_nine (by omega) h9]
    · let e : (Fin 3 ⊕ Fin (Fintype.card V - 3)) ≃ V :=
        (Fintype.equivFinOfCardEq (card_graphK3_vertex (by omega))).trans (Fintype.equivFin V).symm
      let K : SimpleGraph V := (graphK3 (Fintype.card V)).map e.toEmbedding
      have hK_iso : K ≃g graphK3 (Fintype.card V) := (Iso.map e (graphK3 (Fintype.card V))).symm
      refine ⟨K, inferInstance, fun h ↦
        not_hasDCC1_graphK3 _ ((Iso.hasDCC1_iff hK_iso).mp h), ?_⟩
      rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ hK_iso,
        adjSpectralRadius_graphK3_of_three_le (by omega), dcc1SpectralBound_of_ten_le (by omega)]

private lemma isDCC1ExtremalGraph_of_max_five_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    IsDCC1ExtremalGraph G := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn := connected_of_max_dcc1Free hDCC1 hmax
  obtain ⟨x, u, hx_pos, _, hx_eig, _, hx_max⟩ := exists_max_perron_vector hconn
  have hcut : ∀ v ≠ u, ¬ IsCutVertex G v := fun _ hvu ↦
    not_isCutVertex_of_max_dcc1Free hDCC1 hmax hx_pos hx_eig hx_max hvu
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  rw [isDCC1ExtremalGraph_def]
  by_cases hX0s : (partX0Star G X Y).Nonempty
  · by_cases hsum5 : 5 ≤ (partX0Star G X Y).card + (partY0 G X Y).card
    · obtain ⟨h10, hiso⟩ := case1_partX0Star_partY0_five_le h5 hDCC1 hconn hmax hspec
        hx_pos hx_eig hx_max hcut hsum5
      split_ifs <;> omega
    · have hle4 : (partX0Star G (G.neighborFinset u)
          (Finset.univ \ insert u (G.neighborFinset u))).card +
        (partY0 G (G.neighborFinset u)
          (Finset.univ \ insert u (G.neighborFinset u))).card ≤ 4 := by
        dsimp only [X, Y] at hsum5; omega
      obtain ⟨h5eq, hiso⟩ := case2_partX0Star_nonempty h5 hDCC1 hconn hmax hspec
        hx_pos hx_eig hx_max hcut hle4 hX0s
      split_ifs <;> omega
  · have hX0s_e : partX0Star G X Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX0s
    by_cases hX0p : (partX0Prime G X Y).Nonempty
    · exact absurd (case32_partX0Prime_nonempty h5 hDCC1 hconn hmax hspec
        hx_pos hx_eig hx_max hcut hX0s_e hX0p) False.elim
    · have hX0p_e : partX0Prime G X Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX0p
      have hX0_e : partX0 G X = ∅ := by
        rw [← partX0Star_union_partX0Prime G X Y, hX0s_e, hX0p_e, Finset.empty_union]
      obtain ⟨h6, h9, hiso⟩ := case31_partX0_empty h5 hDCC1 hconn hmax hspec
        hx_pos hx_eig hx_max hcut hX0_e
      split_ifs <;> omega

end Helpers

/-! ### 2. Main Theorem 1.2, Section 5 Corollary, and Joint Non-Vacuity -/

/-- **Theorem 1.2 (`\label{double2}`, `\eqref{FFF}`)**: If `G` is a nonempty finite simple graph on
`n` vertices containing no `DCC₁` (`¬ HasDCC1 G`), then `G.adjSpectralRadius ≤ dcc1SpectralBound n`,
with equality if and only if `IsDCC1ExtremalGraph G` (`G` is isomorphic to $K_n$ for `n ≤ 4`,
$F_1$ for `n = 5`, $K_{1,1,n-2}$ for `6 ≤ n ≤ 9`, or $K_{3,n-3}$ for `10 ≤ n`). -/
theorem adjSpectralRadius_le_dcc1SpectralBound_of_not_hasDCC1 {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDCC1 G) :
    G.adjSpectralRadius ≤ dcc1SpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = dcc1SpectralBound (Fintype.card V) ↔ IsDCC1ExtremalGraph G) := by
  classical
  by_cases h4 : Fintype.card V ≤ 4
  · rw [isDCC1ExtremalGraph_def]
    have hbd := adjSpectralRadius_le_dcc1SpectralBound_of_card_le_four (G := G) h4
    split_ifs; exact hbd
  have h5 : 5 ≤ Fintype.card V := by omega
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H ↦ ¬ HasDCC1 H)
  have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  obtain ⟨M, hMS, hM_max⟩ :=
    S.exists_max_image (fun H : SimpleGraph V ↦ H.adjSpectralRadius) ⟨G, hGS⟩
  have hM_max' : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ M.adjSpectralRadius :=
    fun H dH hH ↦ (adjSpectralRadius_congr dH _).trans_le
      (hM_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩))
  obtain ⟨K, dK, hK_dcc, hK_eq⟩ := exists_not_hasDCC1_eq_dcc1SpectralBound_on V h5
  have hM_spec : dcc1SpectralBound (Fintype.card V) ≤ M.adjSpectralRadius :=
    hK_eq ▸ hM_max' K dK hK_dcc
  have hM_ext : IsDCC1ExtremalGraph M :=
    isDCC1ExtremalGraph_of_max_five_le h5 (Finset.mem_filter.mp hMS).2 hM_max' hM_spec
  have hM_eq : M.adjSpectralRadius = dcc1SpectralBound (Fintype.card V) :=
    adjSpectralRadius_eq_dcc1SpectralBound_of_isDCC1ExtremalGraph hM_ext
  have hGM : G.adjSpectralRadius ≤ M.adjSpectralRadius :=
    (adjSpectralRadius_congr _ (Classical.decRel G.Adj)).trans_le (hM_max G hGS)
  refine ⟨hGM.trans_eq hM_eq, fun heq ↦ ?_,
    adjSpectralRadius_eq_dcc1SpectralBound_of_isDCC1ExtremalGraph⟩
  exact isDCC1ExtremalGraph_of_max_five_le h5 hG
    (fun H dH hH ↦ (hM_max' H dH hH).trans_eq (hM_eq.trans heq.symm)) heq.ge

/-- **Section 5 5-vertex `(K₁ ∨ P₄)`-free corollary (`main.tex` lines 1382–1384)**: any 5-vertex
graph containing no copies of `K₁ ∨ P₄` (`fanFourGraph.Free G`) satisfies
`G.adjSpectralRadius ≤ graphF1.adjSpectralRadius`, with equality iff `Nonempty (G ≃g graphF1)`. -/
theorem adjSpectralRadius_le_graphF1_of_card_five_fanFourGraph_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hfree : fanFourGraph.Free G) :
    G.adjSpectralRadius ≤ graphF1.adjSpectralRadius ∧
      (G.adjSpectralRadius = graphF1.adjSpectralRadius ↔ Nonempty (G ≃g graphF1)) := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hG : ¬ HasDCC1 G :=
    (five_vertex_hasDCC1_iff_not_free_fanFourGraph hcard G).not.mpr (not_not.mpr hfree)
  obtain ⟨hle, heq_iff⟩ := adjSpectralRadius_le_dcc1SpectralBound_of_not_hasDCC1 hG
  rw [hcard, dcc1SpectralBound_five] at hle heq_iff
  refine ⟨hle, heq_iff.trans ?_⟩
  rw [isDCC1ExtremalGraph_def]
  split_ifs <;> first | omega | rfl

/-- Joint non-vacuity witnesses across all four branches of Theorem 1.2 (`\label{double2}`,
`n ∈ {3, 5, 6, 10}`): connected `DCC₁`-free graphs attaining `dcc1SpectralBound n` and
`IsDCC1ExtremalGraph G`. -/
theorem exists_not_hasDCC1_eq_dcc1SpectralBound_branches :
    ∀ n ∈ ({3, 5, 6, 10} : Finset ℕ),
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = n ∧ G.Connected ∧ ¬ HasDCC1 G ∧
          G.adjSpectralRadius = dcc1SpectralBound n ∧ IsDCC1ExtremalGraph G := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · refine ⟨Fin 3, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 3)), inferInstance,
      Fintype.card_fin 3, connected_top, not_hasDCC1_of_card_le_four (by decide), ?_, ?_⟩
    · rw [adjSpectralRadius_top, Fintype.card_fin, dcc1SpectralBound_of_le_four (by omega)]
    · rw [isDCC1ExtremalGraph_def, Fintype.card_fin]
      split_ifs <;> first | omega | exact ⟨Iso.refl⟩
  · have h5c : Fintype.card (Fin 2 ⊕ {y : Fin 4 // y ≠ 0}) = 5 := by decide
    refine ⟨Fin 2 ⊕ {y : Fin 4 // y ≠ 0}, inferInstance, inferInstance, graphF1, inferInstance,
      h5c, connected_graphF1, not_hasDCC1_graphF1, dcc1SpectralBound_five.symm, ?_⟩
    rw [isDCC1ExtremalGraph_def, h5c]
    split_ifs <;> first | omega | exact ⟨Iso.refl⟩
  · refine ⟨Σ i : Fin 3, Fin (![1, 1, 6 - 2] i), inferInstance, ⟨⟨0, ⟨0, by simp⟩⟩⟩,
      graphK11 6, inferInstance, card_graphK11_vertex (by omega),
      connected_graphK11_main, not_hasDCC1_graphK11 6, ?_, ?_⟩
    · rw [adjSpectralRadius_graphK11 (by omega), dccSpectralBound_def,
        dcc1SpectralBound_of_six_le_le_nine (by omega) (by omega)]
    · rw [isDCC1ExtremalGraph_def, card_graphK11_vertex (by omega)]
      split_ifs <;> first | omega | exact ⟨Iso.refl⟩
  · refine ⟨Fin 3 ⊕ Fin (10 - 3), inferInstance, ⟨Sum.inl 0⟩, graphK3 10, inferInstance,
      card_graphK3_vertex (by omega), connected_graphK3_main (by omega), not_hasDCC1_graphK3 10,
      ?_, ?_⟩
    · rw [adjSpectralRadius_graphK3_of_three_le (by omega), dcc1SpectralBound_of_ten_le (by omega)]
    · rw [isDCC1ExtremalGraph_def, card_graphK3_vertex (by omega)]
      split_ifs <;> first | omega | exact ⟨Iso.refl⟩

end Papers.arxiv_2406_17820

end
