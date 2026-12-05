module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wushuang Zhai, Yan Yang, "Counterexamples
   to Two Conjectures on Mean Color Numbers of Graphs", arXiv:2405.01890,
   https://arxiv.org/abs/2405.01890, DOI: https://doi.org/10.1002/jgt.70050. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01890.Defs

import Mathlib.Tactic.Linarith

/-!
# Pendant-Reduction Transfer for Mean Color Counterexamples (`arXiv:2405.01890`)

This module formalizes Lemma 2.5 and Theorem 2.6 from Wushuang Zhai
and Yan Yang, *Counterexamples to two conjectures on mean color numbers of graphs*
(`arXiv:2405.01890`), strictly inside `namespace Papers.arxiv_2405_01890`:

1. **Lemma 2.5 (`dongInvariant_isolate_deleteAllButOne_lt_zero`)**:
   For any vertex `v` of a finite simple graph `G₁` and neighbor `x ∈ G₁.neighborSet v`,
   $\tau((G_1 - v) \cup K_1, G_3, n) < 0$, where $G_3$ is obtained from $G_1$ by deleting all edges
   incident to $v$ other than $vx$.
2. **Theorem 2.6 (`counterexample_dongIsolation_is_counterexample_dongPendantReduction`)**:
   Every counterexample $(G_1, v)$ to Dong's vertex-isolation conjecture automatically satisfies
   $d_{G_1}(v) \ge 2$ and also refutes Dong's pendant-reduction conjecture at $(G_1, v, x)$ for
   every incident neighbor $x \in N_{G_1}(v)$.

## Main declarations

* `Papers.arxiv_2405_01890.dongInvariant_isolate_deleteAllButOne_lt_zero`,
  `Papers.arxiv_2405_01890.counterexample_dongIsolation_is_counterexample_dongPendantReduction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.01890`):

* `\label{7}` (lines 200–210):
  `Papers.arxiv_2405_01890.dongInvariant_isolate_deleteAllButOne_lt_zero`.
* `\label{8}` (lines 221–227):
  `Papers.arxiv_2405_01890.counterexample_dongIsolation_is_counterexample_dongPendantReduction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01890

open SimpleGraph

section Theorem26

variable {V₁ : Type*} [Fintype V₁]

private noncomputable def deleteAllButOneIsoSupEdge (G₁ : SimpleGraph V₁) (v x : V₁)
    (hx : x ∈ G₁.neighborSet v) :
    (G₁.deleteEdges (G₁.incidenceSet v \ {s(v, x)})) ≃g
      (((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit)) ⊔
        edge (Sum.inl ⟨x, (G₁.ne_of_adj hx).symm⟩) (Sum.inr ())) where
  toFun a := by
    classical
    exact if ha : a = v then .inr () else .inl ⟨a, ha⟩
  invFun
    | .inl a => a.1
    | .inr () => v
  left_inv a := by
    dsimp
    by_cases ha : a = v
    · simp [ha]
    · simp [ha]
  right_inv := by
    rintro (⟨a, ha⟩ | ⟨⟩)
    · have hne : a ≠ v := ha
      dsimp
      simp [hne]
    · dsimp
      simp
  map_rel_iff' := by
    intro a b
    dsimp
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb
      simp
    · subst ha
      simp only [↓reduceDIte, hb, sup_adj, sum_adj, edge_adj, deleteEdges_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, reduceCtorEq, Sum.inl.injEq, and_false,
        false_or, true_and, ne_eq, not_false_eq_true, Subtype.ext_iff, and_true]
      constructor
      · intro hbx
        have hbx' : b = x := hbx
        subst hbx'
        refine ⟨hx, fun ⟨_, hne⟩ ↦ hne rfl⟩
      · rintro ⟨hab, hnot⟩
        by_contra hbx
        exact hnot ⟨⟨hab, Sym2.mem_iff.mpr (Or.inl rfl)⟩, fun hpair ↦ by
          rcases Sym2.eq_iff.mp hpair with ⟨_, hEq⟩ | ⟨_, hba⟩
          · exact hbx hEq
          · exact hb hba⟩
    · subst hb
      simp only [ha, ↓reduceDIte, sup_adj, sum_adj, edge_adj, deleteEdges_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, reduceCtorEq, Sum.inl.injEq, and_false,
        false_or, and_true, ne_eq, not_false_eq_true, Subtype.ext_iff, or_false]
      constructor
      · intro hax
        have hax' : a = x := hax
        subst hax'
        refine ⟨G₁.adj_symm hx, fun ⟨_, hne⟩ ↦ hne Sym2.eq_swap⟩
      · rintro ⟨hab, hnot⟩
        by_contra hax
        exact hnot ⟨⟨hab, Sym2.mem_iff.mpr (Or.inr rfl)⟩, fun hpair ↦ by
          rcases Sym2.eq_iff.mp hpair with ⟨hab', _⟩ | ⟨hEq, _⟩
          · exact ha hab'
          · exact hax hEq⟩
    · simp only [ha, hb, ↓reduceDIte, sup_adj, sum_adj, edge_adj, deleteEdges_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, and_false, false_and, or_self,
        or_false, comap_adj, Function.Embedding.coe_subtype]
      refine ⟨fun hab ↦ ⟨hab, fun ⟨⟨_, hmem⟩, _⟩ ↦ ?_⟩, fun ⟨hab, _⟩ ↦ hab⟩
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact ha rfl
      · exact hb rfl

/-- Applying the pendant-edge comparison to `G₁ - v` and `G₃` (obtained by deleting all edges
incident to `v` except `s(v, x)`) yields $\tau((G_1 - v) \cup K_1, G_3, n) < 0$. -/
theorem dongInvariant_isolate_deleteAllButOne_lt_zero (G₁ : SimpleGraph V₁) (v x : V₁)
    [Fintype ({v}ᶜ : Set V₁)] (hx : x ∈ G₁.neighborSet v) :
    ((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit)).dongInvariant
        (G₁.deleteEdges (G₁.incidenceSet v \ {s(v, x)})) (Fintype.card V₁ : ℤ) < 0 := by
  classical
  have hcard_compl : Fintype.card ({v}ᶜ : Set V₁) = Fintype.card V₁ - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard1 : (Fintype.card ({v}ᶜ : Set V₁) + 1 : ℤ) = (Fintype.card V₁ : ℤ) := by omega
  let x' : ({v}ᶜ : Set V₁) := ⟨x, (G₁.ne_of_adj hx).symm⟩
  let G₀ := G₁.induce ({v}ᶜ : Set V₁)
  have hiso := deleteAllButOneIsoSupEdge G₁ v x hx
  rw [Iso.dongInvariant_eq_right _ hiso, ← hcard1]
  exact dongInvariant_sum_bot_sup_edge_neg G₀ x' ()

/-- Every counterexample `(G₁, v)` to Dong's vertex-isolation inequality automatically satisfies
`2 ≤ (G₁.neighborSet v).ncard` (hence `1 ≤ (G₁.neighborSet v).ncard`) and is also a counterexample
to Dong's pendant-reduction inequality for every retained incident edge `s(v, x)`. -/
theorem counterexample_dongIsolation_is_counterexample_dongPendantReduction
    (G₁ : SimpleGraph V₁) (v : V₁) [Fintype ({v}ᶜ : Set V₁)]
    (hcounter : ¬ DongIsolationConjectureAt G₁ v) :
    2 ≤ (G₁.neighborSet v).ncard ∧
      ∀ x ∈ G₁.neighborSet v, ¬ DongPendantReductionConjectureAt G₁ v x := by
  classical
  rw [dongIsolationConjectureAt_iff, not_le] at hcounter
  have hcard_compl : Fintype.card ({v}ᶜ : Set V₁) = Fintype.card V₁ - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard_eq : Fintype.card V₁ = Fintype.card (↥({v}ᶜ : Set V₁) ⊕ Unit) := by
    rw [Fintype.card_sum, Fintype.card_unique (α := Unit), hcard_compl]
    omega
  have htau₁₂ :
      G₁.dongInvariant ((G₁.induce ({v}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit))
        (Fintype.card V₁ : ℤ) < 0 :=
    (G₁.meanColorNumber_lt_iff_dongInvariant_lt _ hpos hcard_eq).mp hcounter
  have hpendant : ∀ x ∈ G₁.neighborSet v, ¬ DongPendantReductionConjectureAt G₁ v x := by
    intro x hx
    rw [dongPendantReductionConjectureAt_iff, not_le]
    have htau₂₃ := dongInvariant_isolate_deleteAllButOne_lt_zero G₁ v x hx
    have htau₁₃ :
        G₁.dongInvariant (G₁.deleteEdges (G₁.incidenceSet v \ {s(v, x)}))
          (Fintype.card V₁ : ℤ) < 0 :=
      dongInvariant_lt_of_lt hcard_eq hcard_eq.symm htau₁₂ htau₂₃
    exact (G₁.meanColorNumber_lt_iff_dongInvariant_lt _ hpos rfl).mpr htau₁₃
  refine ⟨?_, hpendant⟩
  by_contra hlt
  have hle : (G₁.neighborSet v).ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hempty : G₁.neighborSet v = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    have hconj := (dongIsolationConjectureAt_of_neighborSet_empty G₁ v hempty).2.2
    rw [dongIsolationConjectureAt_iff] at hconj
    linarith
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
    have hx_mem : x ∈ G₁.neighborSet v := by rw [hx]; exact Set.mem_singleton x
    have hconj := (dongPendantReductionConjectureAt_of_ncard_eq_one G₁ v x h1 hx_mem).2
    exact hpendant x hx_mem hconj

end Theorem26

end Papers.arxiv_2405_01890
