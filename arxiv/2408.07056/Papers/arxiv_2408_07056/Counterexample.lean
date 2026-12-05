module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GraphFactor.PetersenTwoFactor
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Cubic Bridge Counterexample Without a `2`-Factor

This module constructs and verifies under standard Lean axioms the explicit `16`-vertex
`3`-regular connected nonbipartite simple graph admitting no `2`-factor
(`cubicBridgeCounterexample`), consisting of a central vertex `0` joined by three bridges to the
roots `1`, `6`, `11` of three isomorphic `5`-vertex cubic petals.

By handshaking parity on each `5`-vertex petal, no `2`-factor can cross any of the three bridges
incident to the central vertex `0`, leaving `0` with degree `0` in any putative `2`-factor. This
graph demonstrates both why odd-regular nonbipartite connected graphs require component-regular
`{1, 2}`-factors rather than `2`-factors, and that the odd-regular spanning-even-tree theorem is
jointly satisfiable outside the `2`-factor regime (see
`Papers.arxiv_2408_07056.exists_isSpanningEvenTree_cubicBridgeCounterexample` in
`Papers/arxiv_2408_07056/SpanningEvenTree.lean`).

## Main declarations

- `Papers.arxiv_2408_07056.cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.isRegularOfDegree_cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.connected_cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.not_isBipartite_cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.not_exists_isKFactor_two_cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.cubicBridgeCounterexample_props`

## Source correspondence

Corresponds to  (Figure 1) in Section 1 of `arXiv:2408.07056v1`
(`main.tex`, lines 90, 95–140).
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

/-- The `16`-vertex `3`-regular connected nonbipartite graph consisting of a central vertex `0`
joined by three bridges to the roots `1`, `6`, `11` of three isomorphic `5`-vertex petals
`{1, 2, 3, 4, 5}`, `{6, 7, 8, 9, 10}`, and `{11, 12, 13, 14, 15}`. -/
@[expose]
def cubicBridgeCounterexample : SimpleGraph (Fin 16) where
  Adj u v := s(u, v) ∈ [s(0, 1), s(0, 6), s(0, 11),
    s(1, 2), s(1, 4), s(2, 3), s(2, 5), s(4, 3), s(4, 5), s(3, 5),
    s(6, 7), s(6, 9), s(7, 8), s(7, 10), s(9, 8), s(9, 10), s(8, 10),
    s(11, 12), s(11, 14), s(12, 13), s(12, 15), s(14, 13), s(14, 15), s(13, 15)]
  symm.symm u v h := by rw [@Sym2.eq_swap _ v u]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Decidability of adjacency in `cubicBridgeCounterexample`. -/
instance instDecidableRelCubicBridgeCounterexampleAdj :
    DecidableRel cubicBridgeCounterexample.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ [s(0, 1), s(0, 6), s(0, 11),
    s(1, 2), s(1, 4), s(2, 3), s(2, 5), s(4, 3), s(4, 5), s(3, 5),
    s(6, 7), s(6, 9), s(7, 8), s(7, 10), s(9, 8), s(9, 10), s(8, 10),
    s(11, 12), s(11, 14), s(12, 13), s(12, 15), s(14, 13), s(14, 15), s(13, 15)]))

/-- Definitional expansion of adjacency in `cubicBridgeCounterexample`. -/
theorem cubicBridgeCounterexample_def (u v : Fin 16) :
    cubicBridgeCounterexample.Adj u v = (s(u, v) ∈ [s(0, 1), s(0, 6), s(0, 11),
      s(1, 2), s(1, 4), s(2, 3), s(2, 5), s(4, 3), s(4, 5), s(3, 5),
      s(6, 7), s(6, 9), s(7, 8), s(7, 10), s(9, 8), s(9, 10), s(8, 10),
      s(11, 12), s(11, 14), s(12, 13), s(12, 15), s(14, 13), s(14, 15), s(13, 15)]) := by rfl

@[simp, grind =]
theorem cubicBridgeCounterexample_adj {u v : Fin 16} :
    cubicBridgeCounterexample.Adj u v ↔ s(u, v) ∈ [s(0, 1), s(0, 6), s(0, 11),
      s(1, 2), s(1, 4), s(2, 3), s(2, 5), s(4, 3), s(4, 5), s(3, 5),
      s(6, 7), s(6, 9), s(7, 8), s(7, 10), s(9, 8), s(9, 10), s(8, 10),
      s(11, 12), s(11, 14), s(12, 13), s(12, 15), s(14, 13), s(14, 15), s(13, 15)] := by rfl

/-- `cubicBridgeCounterexample` is `3`-regular. -/
theorem isRegularOfDegree_cubicBridgeCounterexample :
    cubicBridgeCounterexample.IsRegularOfDegree 3 := by
  intro u
  fin_cases u <;> decide

/-- `cubicBridgeCounterexample` is connected. -/
theorem connected_cubicBridgeCounterexample : cubicBridgeCounterexample.Connected := by
  have h1 : cubicBridgeCounterexample.Reachable 0 1 := Adj.reachable (by decide)
  have h2 : cubicBridgeCounterexample.Reachable 0 2 := h1.trans (Adj.reachable (by decide))
  have h6 : cubicBridgeCounterexample.Reachable 0 6 := Adj.reachable (by decide)
  have h7 : cubicBridgeCounterexample.Reachable 0 7 := h6.trans (Adj.reachable (by decide))
  have h11 : cubicBridgeCounterexample.Reachable 0 11 := Adj.reachable (by decide)
  have h12 : cubicBridgeCounterexample.Reachable 0 12 := h11.trans (Adj.reachable (by decide))
  have h0 : ∀ v : Fin 16, cubicBridgeCounterexample.Reachable 0 v := fun v ↦ by
    fin_cases v
    exacts [.rfl, h1, h2, h2.trans (Adj.reachable (by decide)),
      h1.trans (Adj.reachable (by decide)), h2.trans (Adj.reachable (by decide)),
      h6, h7, h7.trans (Adj.reachable (by decide)),
      h6.trans (Adj.reachable (by decide)), h7.trans (Adj.reachable (by decide)),
      h11, h12, h12.trans (Adj.reachable (by decide)),
      h11.trans (Adj.reachable (by decide)), h12.trans (Adj.reachable (by decide))]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `cubicBridgeCounterexample` is nonbipartite (witnessed by the triangle `{3, 4, 5}`). -/
theorem not_isBipartite_cubicBridgeCounterexample :
    ¬ cubicBridgeCounterexample.IsBipartite := by
  rintro ⟨c⟩
  have h34 := Fin.val_ne_of_ne (c.valid (show cubicBridgeCounterexample.Adj 3 4 by decide))
  have h35 := Fin.val_ne_of_ne (c.valid (show cubicBridgeCounterexample.Adj 3 5 by decide))
  have h45 := Fin.val_ne_of_ne (c.valid (show cubicBridgeCounterexample.Adj 4 5 by decide))
  have hc3 := (c 3).isLt; have hc4 := (c 4).isLt; have hc5 := (c 5).isLt
  omega

private lemma not_adj_bridge_of_isKFactor_two {V : Type*} [Finite V] {G F : SimpleGraph V}
    (hF : G.IsKFactor F 2) (P : Finset V) {a r : V} (ha : a ∉ P) (hr : r ∈ P)
    (hcut : ∀ u ∈ P, ∀ v ∉ P, G.Adj u v → u = r ∧ v = a) :
    ¬ F.Adj a r := by
  cases nonempty_fintype V
  classical
  intro har
  have hind : ∑ u ∈ P, (F.neighborFinset u ∩ P).card =
      2 * (F.induce (P : Set V)).edgeFinset.card := by
    rw [← (F.induce (P : Set V)).sum_degrees_eq_twice_card_edges,
      ← Finset.sum_attach P fun u ↦ (F.neighborFinset u ∩ P).card]
    refine Finset.sum_equiv (Equiv.refl _) (fun _ ↦ by simp) fun ⟨u, hu⟩ _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      exact (mem_neighborFinset _ _ _).mpr hw.1
    · rintro ⟨w, hw⟩ hmem
      have hadj : F.Adj u w := (mem_neighborFinset (F.induce (P : Set V)) ⟨u, hu⟩ ⟨w, hw⟩).mp hmem
      exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset F u w).mpr hadj, hw⟩, rfl⟩
  have hout : ∑ u ∈ P, (F.neighborFinset u \ P).card = 1 := by
    rw [Finset.sum_eq_single r]
    · have heq : F.neighborFinset r \ P = {a} := by
        ext v
        simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun ⟨hrv, hv⟩ ↦ (hcut r hr v hv (hF.le hrv)).2, fun h ↦ h ▸ ⟨har.symm, ha⟩⟩
      simp [heq]
    · intro u hu hur
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_sdiff, mem_neighborFinset] at hv
      exact hur (hcut u hu v hv.2 (hF.le hv.1)).1
    · exact fun h ↦ (h hr).elim
  have htot : ∑ u ∈ P, F.degree u = P.card * 2 := by
    rw [Finset.sum_congr rfl fun u _ ↦ hF.degree_eq u, Finset.sum_const, smul_eq_mul]
  have hsplit : ∑ u ∈ P, F.degree u =
      (∑ u ∈ P, (F.neighborFinset u ∩ P).card) + ∑ u ∈ P, (F.neighborFinset u \ P).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  omega

/-- `cubicBridgeCounterexample` has no `2`-factor: by handshaking on each `5`-vertex petal, none
of the three bridges incident to `0` can belong to a `2`-factor. -/
theorem not_exists_isKFactor_two_cubicBridgeCounterexample :
    ¬ ∃ F : SimpleGraph (Fin 16), cubicBridgeCounterexample.IsKFactor F 2 := by
  rintro ⟨F, hF⟩
  have hno1 : ¬ F.Adj 0 1 := not_adj_bridge_of_isKFactor_two hF {1, 2, 3, 4, 5}
    (by decide) (by decide) (by intro u; fin_cases u <;> decide)
  have hno6 : ¬ F.Adj 0 6 := not_adj_bridge_of_isKFactor_two hF {6, 7, 8, 9, 10}
    (by decide) (by decide) (by intro u; fin_cases u <;> decide)
  have hno11 : ¬ F.Adj 0 11 := not_adj_bridge_of_isKFactor_two hF {11, 12, 13, 14, 15}
    (by decide) (by decide) (by intro u; fin_cases u <;> decide)
  have hempty : F.neighborSet 0 = ∅ := by
    ext v
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hG : cubicBridgeCounterexample.Adj 0 v := hF.le hadj
    have hv : v = 1 ∨ v = 6 ∨ v = 11 := by fin_cases v <;> revert hG <;> decide
    rcases hv with rfl | rfl | rfl
    exacts [hno1 hadj, hno6 hadj, hno11 hadj]
  have hcard := hF.ncard_neighborSet 0
  rw [hempty, Set.ncard_empty] at hcard
  omega

/-- Combined properties of `cubicBridgeCounterexample`: it is a finite `3`-regular (odd-regular),
nonbipartite, connected simple graph admitting no `2`-factor. -/
theorem cubicBridgeCounterexample_props :
    cubicBridgeCounterexample.IsRegularOfDegree 3 ∧ Odd 3 ∧
      ¬ cubicBridgeCounterexample.IsBipartite ∧ cubicBridgeCounterexample.Connected ∧
      ¬ ∃ F : SimpleGraph (Fin 16), cubicBridgeCounterexample.IsKFactor F 2 :=
  ⟨isRegularOfDegree_cubicBridgeCounterexample, by decide,
    not_isBipartite_cubicBridgeCounterexample, connected_cubicBridgeCounterexample,
    not_exists_isKFactor_two_cubicBridgeCounterexample⟩

end Papers.arxiv_2408_07056
