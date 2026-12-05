module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15776.OptimalSubhypergraphs

import Mathlib.Tactic.Linarith

/-!
# Preprocessing Dimensionality Reduction and Connected-Component Decomposition

Formalizes the two dimensionality-reduction strategies of Section 4.2 of Blanco, González, and
Gagrani (`arXiv:2412.15776v2`) under standard Lean axioms: iterative pruning of non-self-sufficient
nodes and hyperarcs to a greatest fixed-point core (`reducedCore`), and connected-component
decomposition of the optimal subhypergraph Maximal Amplification Factor across weakly connected
components (`optimalSubhypergraphMAF_eq_sup_components`, `optMINLPVal_eq_sup_components`).

## Main declarations
- Preprocessing reduction: `pruneNodesArcs`, `reducedCore`, `pruneNodesArcs_reducedCore_eq`,
  `subset_reducedCore_of_isSelfSufficient`, `support_subset_reducedCore_of_mem_minlpDomain`.
- Connected-component decomposition (Theorem 6): `optimalSubhypergraphMAF`,
  `optimalSubhypergraphMAF_eq_sup_components`, `optimalSubhypergraphMAF_eq_sup_activeComponents`,
  `feasibleComponents`, `feasibleComponents_nonempty`, `optMINLPVal_eq_sup_components`,
  `optMINLPVal_eq_sup_activeComponents`.

## Source correspondence
- `arXiv:2412.15776v2`, Section 4.2:
  - Iterative dimensionality reduction (removing non-self-sufficient rows and columns):
    `pruneNodesArcs`, `reducedCore`, `pruneNodesArcs_reducedCore_eq`,
    `subset_reducedCore_of_isSelfSufficient`, `support_subset_reducedCore_of_mem_minlpDomain`.
  - Clustering into Connected Components and Theorem 6: `optimalSubhypergraphMAF`,
    `optimalSubhypergraphMAF_eq_sup_components`, `optimalSubhypergraphMAF_eq_sup_activeComponents`,
    `optMINLPVal_eq_sup_components`, `optMINLPVal_eq_sup_activeComponents`.
-/

public section

open Set
open scoped ENNReal Finset

namespace Papers.arxiv_2412_15776

section PreprocessingReduction
variable {V A : Type*}

/-- One-step null-row/column pruning operator on `Finset V × Finset A`. -/
noncomputable def pruneNodesArcs (H : MultiDirectedHypergraph V A)
    (P : Finset V × Finset A) : Finset V × Finset A :=
  (@Finset.filter V (fun v ↦ (∃ a ∈ P.2, 0 < H.inMult v a) ∧ (∃ a' ∈ P.2, 0 < H.outMult v a'))
    (Classical.decPred _) P.1,
   @Finset.filter A (fun a ↦ (∃ v ∈ P.1, 0 < H.inMult v a) ∧ (∃ v' ∈ P.1, 0 < H.outMult v' a))
    (Classical.decPred _) P.2)
theorem pruneNodesArcs_def (H : MultiDirectedHypergraph V A) (P : Finset V × Finset A) :
    pruneNodesArcs H P =
      (@Finset.filter V (fun v ↦ (∃ a ∈ P.2, 0 < H.inMult v a) ∧ (∃ a' ∈ P.2, 0 < H.outMult v a'))
        (Classical.decPred _) P.1,
       @Finset.filter A (fun a ↦ (∃ v ∈ P.1, 0 < H.inMult v a) ∧ (∃ v' ∈ P.1, 0 < H.outMult v' a))
        (Classical.decPred _) P.2) := by rfl
@[simp, grind =] theorem mem_pruneNodesArcs_fst_iff {H : MultiDirectedHypergraph V A}
    {P : Finset V × Finset A} {v : V} : v ∈ (pruneNodesArcs H P).1 ↔
      v ∈ P.1 ∧ (∃ a ∈ P.2, 0 < H.inMult v a) ∧ (∃ a' ∈ P.2, 0 < H.outMult v a') := by
  rw [pruneNodesArcs_def]; exact @Finset.mem_filter V _ (Classical.decPred _) P.1 v
@[simp, grind =] theorem mem_pruneNodesArcs_snd_iff {H : MultiDirectedHypergraph V A}
    {P : Finset V × Finset A} {a : A} : a ∈ (pruneNodesArcs H P).2 ↔
      a ∈ P.2 ∧ (∃ v ∈ P.1, 0 < H.inMult v a) ∧ (∃ v' ∈ P.1, 0 < H.outMult v' a) := by
  rw [pruneNodesArcs_def]; exact @Finset.mem_filter A _ (Classical.decPred _) P.2 a

/-- Stabilized reduced node/arc core `(pruneNodesArcs H)^[H.nodes.card + H.arcs.card]
(H.nodes, H.arcs)`. -/
noncomputable def reducedCore (H : MultiDirectedHypergraph V A) : Finset V × Finset A :=
  (pruneNodesArcs H)^[H.nodes.card + H.arcs.card] (H.nodes, H.arcs)
theorem reducedCore_def (H : MultiDirectedHypergraph V A) :
    reducedCore H = (pruneNodesArcs H)^[H.nodes.card + H.arcs.card] (H.nodes, H.arcs) := by rfl

private lemma pruneNodesArcs_iterate_fixed (H : MultiDirectedHypergraph V A) :
    ∀ (n : ℕ) (P : Finset V × Finset A), P.1.card + P.2.card ≤ n →
      pruneNodesArcs H ((pruneNodesArcs H)^[n] P) = (pruneNodesArcs H)^[n] P
  | 0, P, _ => by
      have h1 : P.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have h2 : P.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      ext x <;> simp [h1, h2]
  | n + 1, P, _ => by
      rw [Function.iterate_succ_apply]
      by_cases heq : pruneNodesArcs H P = P
      · have hfix : ∀ k, (pruneNodesArcs H)^[k] P = P := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, heq]
        rw [heq, hfix n, heq]
      · have hs1 : (pruneNodesArcs H P).1 ⊆ P.1 := fun _ hv ↦ (mem_pruneNodesArcs_fst_iff.mp hv).1
        have hs2 : (pruneNodesArcs H P).2 ⊆ P.2 := fun _ ha ↦ (mem_pruneNodesArcs_snd_iff.mp ha).1
        have hlt : (pruneNodesArcs H P).1.card + (pruneNodesArcs H P).2.card <
            P.1.card + P.2.card := by
          by_cases h1 : (pruneNodesArcs H P).1 = P.1
          · have := Finset.card_lt_card
              (ssubset_iff_subset_ne.mpr ⟨hs2, fun h2 ↦ heq (Prod.ext h1 h2)⟩)
            have := Finset.card_le_card hs1; omega
          · have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs1, h1⟩)
            have := Finset.card_le_card hs2; omega
        exact pruneNodesArcs_iterate_fixed H n (pruneNodesArcs H P) (by omega)

/-- Fixed-point stabilization of `reducedCore H` under `pruneNodesArcs H`. -/
theorem pruneNodesArcs_reducedCore_eq (H : MultiDirectedHypergraph V A) :
    pruneNodesArcs H (reducedCore H) = reducedCore H := by
  rw [reducedCore_def]; exact pruneNodesArcs_iterate_fixed H _ _ le_rfl

/-- Exact preprocessing soundness: every self-sufficient `(H', M)` with `H' ≤ H` lies inside
`reducedCore H`. -/
theorem subset_reducedCore_of_isSelfSufficient {H H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hH' : H' ≤ H) (hSS : IsSelfSufficient H' M) :
    M ⊆ (reducedCore H).1 ∧ H'.arcs ⊆ (reducedCore H).2 := by
  rw [reducedCore_def]
  suffices ∀ k, M ⊆ ((pruneNodesArcs H)^[k] (H.nodes, H.arcs)).1 ∧
      H'.arcs ⊆ ((pruneNodesArcs H)^[k] (H.nodes, H.arcs)).2 from this _
  intro k; induction k with
  | zero => exact ⟨hSS.subset_nodes.trans (MultiDirectedHypergraph.isSubhypergraph_iff.mp hH').1,
      (MultiDirectedHypergraph.isSubhypergraph_iff.mp hH').2.1⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun v hv ↦ mem_pruneNodesArcs_fst_iff.mpr ⟨ih.1 hv, ?_⟩,
        fun a ha ↦ mem_pruneNodesArcs_snd_iff.mpr ⟨ih.2 ha, ?_⟩⟩
      · obtain ⟨⟨a, ha, hout⟩, ⟨a', ha', hin⟩⟩ :=
          isEntitySelfSufficient_iff.mp hSS.entitySelfSufficient v hv
        exact ⟨⟨a', ih.2 ha', hH'.inMult_eq ha' v ▸ hin⟩, ⟨a, ih.2 ha, hH'.outMult_eq ha v ▸ hout⟩⟩
      · obtain ⟨⟨v, hv, hout⟩, ⟨v', hv', hin⟩⟩ :=
          isArcSelfSufficient_iff.mp hSS.arcSelfSufficient a ha
        exact ⟨⟨v', ih.1 hv', hH'.inMult_eq ha v' ▸ hin⟩, ⟨v, ih.1 hv, hH'.outMult_eq ha v ▸ hout⟩⟩

/-- Every `(x, y) ∈ minlpDomain H Δ` is supported inside `reducedCore H`. -/
theorem support_subset_reducedCore_of_mem_minlpDomain {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) :
    selectedNodes H p.2 ⊆ (reducedCore H).1 ∧ selectedArcs H p.1 ⊆ (reducedCore H).2 ∧
      (∀ v ∉ (reducedCore H).1, p.2 v = 0) ∧ (∀ a ∉ (reducedCore H).2, p.1 a = 0) := by
  obtain ⟨_, _, hSS, _⟩ := isSelfSufficient_of_isMINLPStructural (mem_minlpDomain_iff.mp hp)
  have hcore := subset_reducedCore_of_isSelfSufficient (selectedSubhypergraph_le H p.1) hSS
  rw [selectedSubhypergraph_arcs] at hcore
  rcases isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp) with ⟨hx_out, hx_box, hy_bin, _⟩
  refine ⟨hcore.1, hcore.2, fun v hv ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases hvn : v ∈ H.nodes
    · exact ((isBinaryNodeVec_iff.mp hy_bin).2 v hvn).resolve_right
        fun h1 ↦ hv (hcore.1 (mem_selectedNodes_iff.mpr ⟨hvn, h1⟩))
    · exact (isBinaryNodeVec_iff.mp hy_bin).1 v hvn
  · by_cases han : a ∈ H.arcs
    · exact le_antisymm
        (not_lt.mp fun hp_pos ↦ ha (hcore.2 (mem_selectedArcs_iff.mpr ⟨han, hp_pos⟩)))
        (hx_box a han).1
    · exact hx_out a han

end PreprocessingReduction

section ComponentDecomposition
variable {V A : Type*}

/-- Global combinatorial optimal subhypergraph Maximal Amplification Factor. -/
noncomputable def optimalSubhypergraphMAF (H : MultiDirectedHypergraph V A) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (H' : MultiDirectedHypergraph V A) (M : Finset V),
    H' ≤ H ∧ M.Nonempty ∧ IsSelfSufficient H' M ∧ r = maxAmpFactor H' M}
theorem optimalSubhypergraphMAF_def (H : MultiDirectedHypergraph V A) :
    optimalSubhypergraphMAF H = sSup {r : ℝ≥0∞ | ∃ (H' : MultiDirectedHypergraph V A)
      (M : Finset V), H' ≤ H ∧ M.Nonempty ∧ IsSelfSufficient H' M ∧ r = maxAmpFactor H' M} :=
  by rfl

private lemma exists_comp_node {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {v : V}
    (hv : v ∈ H.nodes) :
    ∃ i ∈ I, v ∈ (C i).nodes := by
  let _ := Classical.decEq V
  have hbi : I.biUnion (fun i ↦ (C i).nodes) = H.nodes := by
    simpa [Subsingleton.elim (Classical.decEq V) inferInstance] using hC.biUnion_nodes
  exact Finset.mem_biUnion.mp (hbi.symm ▸ hv)

private lemma exists_comp_arc {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {a : A} (ha : a ∈ H.arcs) :
    ∃ i ∈ I, a ∈ (C i).arcs := by
  let _ := Classical.decEq A
  have hbi : I.biUnion (fun i ↦ (C i).arcs) = H.arcs := by
    simpa [Subsingleton.elim (Classical.decEq A) inferInstance] using hC.biUnion_arcs
  exact Finset.mem_biUnion.mp (hbi.symm ▸ ha)

private lemma comp_arc_of_mult_pos {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {i : ι} (hi : i ∈ I)
    {v : V} (hv : v ∈ (C i).nodes) {a : A} (ha : a ∈ H.arcs)
    (hm : 0 < H.inMult v a ∨ 0 < H.outMult v a) : a ∈ (C i).arcs := by
  obtain ⟨j, hj, haj⟩ := exists_comp_arc hC ha
  by_cases hij : i = j; · exact hij ▸ haj
  rcases hm with h | h <;> [have := hC.inMult_eq_zero_of_ne hi hj hij hv haj;
    have := hC.outMult_eq_zero_of_ne hi hj hij hv haj] <;> omega

private lemma comp_node_of_mult_pos {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {i : ι} (hi : i ∈ I)
    {a : A} (ha : a ∈ (C i).arcs) {v : V} (hv : v ∈ H.nodes)
    (hm : 0 < H.inMult v a ∨ 0 < H.outMult v a) : v ∈ (C i).nodes := by
  obtain ⟨j, hj, hvj⟩ := exists_comp_node hC hv
  by_cases hji : j = i; · exact hji ▸ hvj
  rcases hm with h | h <;> [have := hC.inMult_eq_zero_of_ne hj hi hji hvj ha;
    have := hC.outMult_eq_zero_of_ne hj hi hji hvj ha] <;> omega

/-- Connected-component decomposition for `optimalSubhypergraphMAF` across any component family. -/
theorem optimalSubhypergraphMAF_eq_sup_components {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) :
    optimalSubhypergraphMAF H = I.sup (fun i ↦ optimalSubhypergraphMAF (C i)) := by
  rw [optimalSubhypergraphMAF_def]; apply le_antisymm
  · refine sSup_le <| by
      rintro _ ⟨H', M, hH', ⟨v₀, hv₀⟩, hSS, rfl⟩
      have hH'_nodes := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hH').1
      have hH'_arcs := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hH').2.1
      obtain ⟨i, hi, hv₀_i⟩ := exists_comp_node hC (hH'_nodes (hSS.subset_nodes hv₀))
      let Mi := @Finset.filter V (· ∈ (C i).nodes) (Classical.decPred _) M
      let H'i := (C i).induceArcs (@Finset.filter A (· ∈ (C i).arcs) (Classical.decPred _) H'.arcs)
      have hMi : ∀ {v}, v ∈ Mi ↔ v ∈ M ∧ v ∈ (C i).nodes := fun {v} ↦
        @Finset.mem_filter V (· ∈ (C i).nodes) (Classical.decPred _) M v
      have hH'i_arcs : ∀ {a}, a ∈ H'i.arcs ↔ a ∈ H'.arcs ∧ a ∈ (C i).arcs := fun {a} ↦ by
        rw [(C i).mem_induceArcs_arcs_iff, @Finset.mem_filter A _ (Classical.decPred _) H'.arcs a]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
      have hH'i_le_Ci : H'i ≤ C i := (C i).induceArcs_le _
      have hH'i_le_H : H'i ≤ H := hH'i_le_Ci.trans (hC.subhypergraph i hi)
      have hent_i : IsEntitySelfSufficient H'i Mi := isEntitySelfSufficient_iff.mpr fun v hv ↦ by
        rcases hMi.mp hv with ⟨hvM, hvi⟩
        obtain ⟨⟨a, ha, hout⟩, ⟨a', ha', hin⟩⟩ :=
          isEntitySelfSufficient_iff.mp hSS.entitySelfSufficient v hvM
        have ha_s := hH'i_arcs.mpr ⟨ha, comp_arc_of_mult_pos hC hi hvi (hH'_arcs ha)
          (Or.inr (hH'.outMult_eq ha v ▸ hout))⟩
        have ha'_s := hH'i_arcs.mpr ⟨ha', comp_arc_of_mult_pos hC hi hvi (hH'_arcs ha')
          (Or.inl (hH'.inMult_eq ha' v ▸ hin))⟩
        exact ⟨⟨a, ha_s, (hH'i_le_H.outMult_eq ha_s v).symm ▸ (hH'.outMult_eq ha v ▸ hout)⟩,
          ⟨a', ha'_s, (hH'i_le_H.inMult_eq ha'_s v).symm ▸ (hH'.inMult_eq ha' v ▸ hin)⟩⟩
      have harc_i : IsArcSelfSufficient H'i Mi := isArcSelfSufficient_iff.mpr fun a ha_s ↦ by
        rcases hH'i_arcs.mp ha_s with ⟨ha, hai⟩
        obtain ⟨⟨v, hv, hout⟩, ⟨v', hv', hin⟩⟩ :=
          isArcSelfSufficient_iff.mp hSS.arcSelfSufficient a ha
        exact ⟨⟨v, hMi.mpr ⟨hv, comp_node_of_mult_pos hC hi hai (hH'_nodes (hSS.subset_nodes hv))
            (Or.inr (hH'.outMult_eq ha v ▸ hout))⟩,
            (hH'i_le_H.outMult_eq ha_s v).symm ▸ (hH'.outMult_eq ha v ▸ hout)⟩,
          ⟨v', hMi.mpr ⟨hv', comp_node_of_mult_pos hC hi hai (hH'_nodes (hSS.subset_nodes hv'))
            (Or.inl (hH'.inMult_eq ha v' ▸ hin))⟩,
            (hH'i_le_H.inMult_eq ha_s v').symm ▸ (hH'.inMult_eq ha v' ▸ hin)⟩⟩
      have hSS_i : IsSelfSufficient H'i Mi := isSelfSufficient_iff.mpr ⟨fun v hv ↦ by
        rcases (isEntitySelfSufficient_iff.mp hent_i v hv).1 with ⟨a, _, hp⟩
        exact H'i.mem_nodes_of_mem_tgt (MultiDirectedHypergraph.outMult_pos_iff.mp hp),
        harc_i, hent_i⟩
      have hmaf_le : maxAmpFactor H' M ≤ maxAmpFactor H'i Mi := by
        rw [maxAmpFactor_def]; refine sSup_le <| by
          rintro _ ⟨x, hx, rfl⟩
          refine le_trans ?_ (le_maxAmpFactor (mem_posIntensitySet_iff.mpr fun a ha ↦
            mem_posIntensitySet_iff.mp hx a (hH'i_arcs.mp ha).1))
          rw [ampFactor_apply, ampFactor_apply]
          refine Finset.le_inf fun v hv ↦ (Finset.inf_le (hMi.mp hv).1).trans_eq ?_
          have hvi := (hMi.mp hv).2
          have hsub_a : H'i.arcs ⊆ H'.arcs := fun a ha ↦ (hH'i_arcs.mp ha).1
          have hin_eq : H'.inFlow x v = H'i.inFlow x v := by
            rw [H'.inFlow_def, H'i.inFlow_def, ← Finset.sum_subset hsub_a fun a ha hna ↦ by
              rw [hH'.inMult_eq ha]; simp [Nat.eq_zero_of_not_pos fun hp ↦
                hna (hH'i_arcs.mpr ⟨ha, comp_arc_of_mult_pos hC hi hvi (hH'_arcs ha) (Or.inl hp)⟩)]]
            exact Finset.sum_congr rfl fun a ha ↦ by
              rw [hH'.inMult_eq (hsub_a ha), hH'i_le_H.inMult_eq ha]
          have hout_eq : H'.outFlow x v = H'i.outFlow x v := by
            rw [H'.outFlow_def, H'i.outFlow_def, ← Finset.sum_subset hsub_a fun a ha hna ↦ by
              rw [hH'.outMult_eq ha]; simp [Nat.eq_zero_of_not_pos fun hp ↦
                hna (hH'i_arcs.mpr ⟨ha, comp_arc_of_mult_pos hC hi hvi (hH'_arcs ha) (Or.inr hp)⟩)]]
            exact Finset.sum_congr rfl fun a ha ↦ by
              rw [hH'.outMult_eq (hsub_a ha), hH'i_le_H.outMult_eq ha]
          rw [nodeAmpRatio_apply, nodeAmpRatio_apply, hin_eq, hout_eq]
      have hCi_ge : maxAmpFactor H'i Mi ≤ optimalSubhypergraphMAF (C i) := by
        rw [optimalSubhypergraphMAF_def]
        exact le_sSup ⟨H'i, Mi, hH'i_le_Ci, ⟨v₀, hMi.mpr ⟨hv₀, hv₀_i⟩⟩, hSS_i, rfl⟩
      exact hmaf_le.trans
        (hCi_ge.trans (Finset.le_sup (f := fun j ↦ optimalSubhypergraphMAF (C j)) hi))
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [optimalSubhypergraphMAF_def]; exact sSup_le <| by
      rintro _ ⟨H', M, hH', hM_ne, hSS, rfl⟩
      exact le_sSup ⟨H', M, hH'.trans (hC.subhypergraph i hi), hM_ne, hSS, rfl⟩

/-- Connected-component decomposition of `optimalSubhypergraphMAF` across `H.activeComponents`. -/
theorem optimalSubhypergraphMAF_eq_sup_activeComponents (H : MultiDirectedHypergraph V A) :
    optimalSubhypergraphMAF H =
      H.activeComponents.sup (fun c ↦ optimalSubhypergraphMAF (H.componentSubhypergraph c)) :=
  optimalSubhypergraphMAF_eq_sup_components H.isComponentFamily_activeComponents

/-- Component indices `i ∈ I` whose bounded MINLP domain `minlpDomain (C i) Δ` is nonempty. -/
noncomputable def feasibleComponents (Δ : ℝ) {ι : Type*} (I : Finset ι)
    (C : ι → MultiDirectedHypergraph V A) : Finset ι :=
  @Finset.filter ι (fun i ↦ (minlpDomain (C i) Δ).Nonempty) (Classical.decPred _) I
theorem feasibleComponents_def (Δ : ℝ) {ι : Type*} (I : Finset ι)
    (C : ι → MultiDirectedHypergraph V A) : feasibleComponents Δ I C =
      @Finset.filter ι (fun i ↦ (minlpDomain (C i) Δ).Nonempty) (Classical.decPred _) I := by rfl
@[simp, grind =] theorem mem_feasibleComponents_iff {Δ : ℝ} {ι : Type*} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} {i : ι} :
    i ∈ feasibleComponents Δ I C ↔ i ∈ I ∧ (minlpDomain (C i) Δ).Nonempty := by
  rw [feasibleComponents_def]; exact @Finset.mem_filter ι _ (Classical.decPred _) I i

private lemma sum_ite_sub {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) {m₁ m₂ : ι → ℕ}
    (hm : ∀ i ∈ s, m₁ i = m₂ i) {w₁ w₂ : ι → ℝ} (hw : ∀ i ∈ s, w₁ i = w₂ i)
    (hout : ∀ i ∈ t, i ∉ s → m₂ i = 0 ∨ w₂ i = 0) :
    (∑ i ∈ s, if 0 < m₁ i then w₁ i else 0) = ∑ i ∈ t, if 0 < m₂ i then w₂ i else 0 := by
  rw [← Finset.sum_subset hst]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [hm i hi, hw i hi]
  · intro i hi hni; rcases hout i hi hni with hm0 | hw0 <;> [simp [hm0]; simp [hw0]]

private lemma restrict_mem_minlpDomain_component {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    {Δ : ℝ} {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) {i : ι} (hi : i ∈ I)
    {v₀ : V} (hv₀_sel : v₀ ∈ selectedNodes H p.2) (hv₀_i : v₀ ∈ (C i).nodes) :
    ∃ pi ∈ minlpDomain (C i) Δ, jointAmpObj H p ≤ jointAmpObj (C i) pi := by
  classical
  let xi : A → ℝ := fun a ↦ if a ∈ (C i).arcs then p.1 a else 0
  let yi : V → ℝ := fun v ↦ if v ∈ (C i).nodes then p.2 v else 0
  rcases isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp) with
    ⟨_, hx_box, hy_bin, _, hin_ge, heq4, heq5, _⟩
  have hsub := hC.subhypergraph i hi
  have hns := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hsub).1
  have has := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hsub).2.1
  have hyi_bin : IsBinaryNodeVec (C i) yi := isBinaryNodeVec_iff.mpr
    ⟨fun v hv ↦ by simp [yi, hv],
     fun v hv ↦ by simpa [yi, hv] using (isBinaryNodeVec_iff.mp hy_bin).2 v (hns hv)⟩
  have hyi_v0 : yi v₀ = 1 := by simp [yi, hv₀_i, (mem_selectedNodes_iff.mp hv₀_sel).2]
  have hyi_sum : 1 ≤ ∑ v ∈ (C i).nodes, yi v := by
    simpa [hyi_v0] using Finset.single_le_sum (fun v _ ↦ hyi_bin.nonneg v) hv₀_i
  have hin_i : ∀ v ∈ (C i).nodes, yi v ≤ (C i).inFlow xi v := fun v hv ↦ by
    rw [(C i).inFlow_congr (y := p.1) (fun a ha ↦ by simp [xi, ha]) v, hC.inFlow_eq_of_mem hi hv]
    simpa [yi, hv] using hin_ge v (hns hv)
  have heq4_i : IsLinearEq4 (C i) xi yi := isLinearEq4_iff.mpr fun v hv ↦ by
    have ⟨ho, hi_le⟩ := isLinearEq4_iff.mp heq4 v (hns hv)
    have hso := sum_ite_sub has (fun a ha ↦ hsub.outMult_eq ha v)
      (w₁ := xi) (w₂ := p.1) (fun a ha ↦ by simp [xi, ha]) fun a ha hna ↦
      Or.inl (Nat.eq_zero_of_not_pos fun hp ↦ hna (comp_arc_of_mult_pos hC hi hv ha (Or.inr hp)))
    have hsi := sum_ite_sub has (fun a ha ↦ hsub.inMult_eq ha v)
      (w₁ := xi) (w₂ := p.1) (fun a ha ↦ by simp [xi, ha]) fun a ha hna ↦
      Or.inl (Nat.eq_zero_of_not_pos fun hp ↦ hna (comp_arc_of_mult_pos hC hi hv ha (Or.inl hp)))
    have hyiv : yi v = p.2 v := by simp [yi, hv]
    exact ⟨by rw [hyiv, hso]; exact ho, by rw [hyiv, hsi]; exact hi_le⟩
  have heq5_i : IsLinearEq5 (C i) Δ xi yi := isLinearEq5_iff.mpr fun a ha ↦ by
    have ⟨ho, hi_le⟩ := isLinearEq5_iff.mp heq5 a (has ha)
    have hso := sum_ite_sub hns (fun v _ ↦ hsub.outMult_eq ha v)
      (w₁ := yi) (w₂ := p.2) (fun v hv ↦ by simp [yi, hv]) fun v hv hnv ↦
      Or.inl (Nat.eq_zero_of_not_pos fun hp ↦ hnv (comp_node_of_mult_pos hC hi ha hv (Or.inr hp)))
    have hsi := sum_ite_sub hns (fun v _ ↦ hsub.inMult_eq ha v)
      (w₁ := yi) (w₂ := p.2) (fun v hv ↦ by simp [yi, hv]) fun v hv hnv ↦
      Or.inl (Nat.eq_zero_of_not_pos fun hp ↦ hnv (comp_node_of_mult_pos hC hi ha hv (Or.inl hp)))
    have hxia : xi a = p.1 a := by simp [xi, ha]
    exact ⟨by rw [hxia, hso]; exact ho, by rw [hxia, hsi]; exact hi_le⟩
  have hxi_nn : ∀ a ∈ (C i).arcs, 0 ≤ xi a ∧ xi a ≤ Δ := fun a ha ↦ by
    simpa [xi, ha] using hx_box a (has ha)
  have hxi_sum : 1 ≤ ∑ a ∈ (C i).arcs, xi a :=
    (hyi_v0 ▸ (isLinearEq4_iff.mp heq4_i v₀ hv₀_i).1).trans
      (Finset.sum_le_sum fun a ha ↦ by split_ifs <;> [exact le_rfl; exact (hxi_nn a ha).1])
  have hpi_mem : (xi, yi) ∈ minlpDomain (C i) Δ := mem_minlpDomain_iff.mpr
    (isMINLPStructural_iff.mpr ⟨fun a ha ↦ by simp [xi, ha], hxi_nn, hyi_bin, hyi_sum, hin_i,
      heq4_i, heq5_i, hxi_sum⟩)
  refine ⟨(xi, yi), hpi_mem, ?_⟩
  obtain ⟨hMi_ne, _⟩ := mem_minlpDomain_inFlow_bounds hpi_mem
  rw [jointAmpObj_apply, jointAmpObj_apply, ampFactorReal_apply, ampFactorReal_apply,
    Optimization.Fractional.le_genFracObj_iff_forall_mem hMi_ne]
  intro v hv; rcases mem_selectedNodes_iff.mp hv with ⟨hvi, hyiv⟩
  rw [((C i).outFlow_congr (y := p.1) (fun a ha ↦ by simp [xi, ha]) v).trans
      (hC.outFlow_eq_of_mem hi hvi p.1),
    ((C i).inFlow_congr (y := p.1) (fun a ha ↦ by simp [xi, ha]) v).trans
      (hC.inFlow_eq_of_mem hi hvi p.1)]
  exact Optimization.Fractional.genFracObj_le_of_mem
    (mem_selectedNodes_iff.mpr ⟨hns hvi, by simpa [yi, hvi] using hyiv⟩)

/-- Whenever `minlpDomain H Δ` is nonempty, `feasibleComponents Δ I C` is nonempty. -/
theorem feasibleComponents_nonempty {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {Δ : ℝ}
    (hne : (minlpDomain H Δ).Nonempty) : (feasibleComponents Δ I C).Nonempty := by
  rcases hne with ⟨p, hp⟩; obtain ⟨⟨v₀, hv₀⟩, _⟩ := mem_minlpDomain_inFlow_bounds hp
  obtain ⟨i, hi, hv₀_i⟩ := exists_comp_node hC (mem_selectedNodes_iff.mp hv₀).1
  obtain ⟨pi, hpi, _⟩ := restrict_mem_minlpDomain_component hC hp hi hv₀ hv₀_i
  exact ⟨i, mem_feasibleComponents_iff.mpr ⟨hi, ⟨pi, hpi⟩⟩⟩

/-- Connected-component decomposition for the bounded MINLP optimal value `optMINLPVal H Δ`. -/
theorem optMINLPVal_eq_sup_components {ι : Type*} {H : MultiDirectedHypergraph V A} {I : Finset ι}
    {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C) {Δ : ℝ}
    (hne : (minlpDomain H Δ).Nonempty) :
    optMINLPVal H Δ = (feasibleComponents Δ I C).sup'
      (feasibleComponents_nonempty hC hne) (fun i ↦ optMINLPVal (C i) Δ) := by
  apply le_antisymm
  · obtain ⟨pStar, hpStar, _, hStar_eq⟩ := exists_isMaxOn_jointAmpObj hne; rw [← hStar_eq]
    obtain ⟨⟨v₀, hv₀⟩, _⟩ := mem_minlpDomain_inFlow_bounds hpStar
    obtain ⟨i, hi, hv₀_i⟩ := exists_comp_node hC (mem_selectedNodes_iff.mp hv₀).1
    obtain ⟨pi, hpi, hle⟩ := restrict_mem_minlpDomain_component hC hpStar hi hv₀ hv₀_i
    obtain ⟨_, _, hq_max, hq_eq⟩ := exists_isMaxOn_jointAmpObj ⟨pi, hpi⟩
    exact (hle.trans (hq_eq ▸ isMaxOn_iff.mp hq_max pi hpi)).trans
      (Finset.le_sup' (fun j ↦ optMINLPVal (C j) Δ)
        (mem_feasibleComponents_iff.mpr ⟨hi, ⟨pi, hpi⟩⟩))
  · rw [Finset.sup'_le_iff]; intro i hiJ
    rcases mem_feasibleComponents_iff.mp hiJ with ⟨hi, hCi_ne⟩
    obtain ⟨pi, hpi, _, hpi_eq⟩ := exists_isMaxOn_jointAmpObj hCi_ne; rw [← hpi_eq]
    have hsub := hC.subhypergraph i hi
    have hns := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hsub).1
    have has := (MultiDirectedHypergraph.isSubhypergraph_iff.mp hsub).2.1
    rcases isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hpi) with
      ⟨hx_out, hx_box, hy_bin, hy_sum, hin_ge, heq4, heq5, hx_sum⟩
    obtain ⟨_, ⟨a₀, ha₀⟩, _, _⟩ :=
      isSelfSufficient_of_isMINLPStructural (mem_minlpDomain_iff.mp hpi)
    have hΔ_nn : 0 ≤ Δ :=
      (mem_selectedArcs_iff.mp ha₀).2.le.trans (hx_box a₀ (mem_selectedArcs_iff.mp ha₀).1).2
    have hx_nn_all : ∀ a, 0 ≤ pi.1 a := fun a ↦ by
      by_cases ha : a ∈ (C i).arcs <;> [exact (hx_box a ha).1; simp [hx_out a ha]]
    have hpi_H : pi ∈ minlpDomain H Δ := by
      rw [mem_minlpDomain_iff, isMINLPStructural_iff]
      refine ⟨fun a ha ↦ hx_out a fun hac ↦ ha (has hac), fun a _ ↦ ?_,
        isBinaryNodeVec_iff.mpr ⟨fun v hv ↦
          (isBinaryNodeVec_iff.mp hy_bin).1 v fun hvc ↦ hv (hns hvc),
          fun v _ ↦ by by_cases hvc : v ∈ (C i).nodes <;>
            [exact (isBinaryNodeVec_iff.mp hy_bin).2 v hvc;
             exact Or.inl ((isBinaryNodeVec_iff.mp hy_bin).1 v hvc)]⟩,
        (Finset.sum_subset hns fun v _ ↦ (isBinaryNodeVec_iff.mp hy_bin).1 v) ▸ hy_sum,
        fun v _ ↦ ?_, isLinearEq4_iff.mpr fun v _ ↦ ?_, isLinearEq5_iff.mpr fun a _ ↦ ?_,
        (Finset.sum_subset has fun a _ ↦ hx_out a) ▸ hx_sum⟩
      · by_cases hac : a ∈ (C i).arcs
        · exact hx_box a hac
        · exact ⟨by simp [hx_out a hac], by simp [hx_out a hac, hΔ_nn]⟩
      · by_cases hvc : v ∈ (C i).nodes
        · rw [← hC.inFlow_eq_of_mem hi hvc]; exact hin_ge v hvc
        · rw [(isBinaryNodeVec_iff.mp hy_bin).1 v hvc]
          exact H.inFlow_nonneg (fun a _ ↦ hx_nn_all a) v
      · by_cases hvc : v ∈ (C i).nodes
        · have ⟨ho, hi_le⟩ := isLinearEq4_iff.mp heq4 v hvc
          exact ⟨sum_ite_sub has (fun a ha ↦ hsub.outMult_eq ha v) (fun _ _ ↦ rfl)
              (fun a _ hna ↦ Or.inr (hx_out a hna)) ▸ ho,
            sum_ite_sub has (fun a ha ↦ hsub.inMult_eq ha v) (fun _ _ ↦ rfl)
              (fun a _ hna ↦ Or.inr (hx_out a hna)) ▸ hi_le⟩
        · rw [(isBinaryNodeVec_iff.mp hy_bin).1 v hvc]
          exact ⟨Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hx_nn_all a; linarith],
            Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hx_nn_all a; linarith]⟩
      · by_cases hac : a ∈ (C i).arcs
        · have ⟨ho, hi_le⟩ := isLinearEq5_iff.mp heq5 a hac
          exact ⟨sum_ite_sub hns (fun v _ ↦ hsub.outMult_eq hac v) (fun _ _ ↦ rfl)
              (fun v _ hnv ↦ Or.inr ((isBinaryNodeVec_iff.mp hy_bin).1 v hnv)) ▸ ho,
            sum_ite_sub hns (fun v _ ↦ hsub.inMult_eq hac v) (fun _ _ ↦ rfl)
              (fun v _ hnv ↦ Or.inr ((isBinaryNodeVec_iff.mp hy_bin).1 v hnv)) ▸ hi_le⟩
        · rw [hx_out a hac]
          exact ⟨mul_nonneg hΔ_nn (Finset.sum_nonneg fun v _ ↦ by
              split_ifs <;> [exact hy_bin.nonneg v; linarith]),
            mul_nonneg hΔ_nn (Finset.sum_nonneg fun v _ ↦ by
              split_ifs <;> [exact hy_bin.nonneg v; linarith])⟩
    have hsel_eq : selectedNodes (C i) pi.2 = selectedNodes H pi.2 := by
      ext v; simp only [mem_selectedNodes_iff]
      refine ⟨fun ⟨hv, hy1⟩ ↦ ⟨hns hv, hy1⟩, fun ⟨_, hy1⟩ ↦ ⟨?_, hy1⟩⟩
      by_contra hnv; linarith [(isBinaryNodeVec_iff.mp hy_bin).1 v hnv]
    have hobj_eq : jointAmpObj (C i) pi = jointAmpObj H pi := by
      obtain ⟨hMi_ne, _⟩ := mem_minlpDomain_inFlow_bounds hpi
      rw [jointAmpObj_apply, jointAmpObj_apply, ← hsel_eq, ampFactorReal_apply, ampFactorReal_apply,
        Optimization.Fractional.genFracObj_eq_inf' hMi_ne,
        Optimization.Fractional.genFracObj_eq_inf' hMi_ne]
      exact Finset.inf'_congr hMi_ne rfl fun v hv ↦ by
        rw [hC.outFlow_eq_of_mem hi (mem_selectedNodes_iff.mp hv).1,
          hC.inFlow_eq_of_mem hi (mem_selectedNodes_iff.mp hv).1]
    obtain ⟨_, _, hStar_max, hStar_eq⟩ := exists_isMaxOn_jointAmpObj hne
    rw [hobj_eq, ← hStar_eq]; exact isMaxOn_iff.mp hStar_max pi hpi_H

/-- Connected-component decomposition of `optMINLPVal` across `H.activeComponents`. -/
theorem optMINLPVal_eq_sup_activeComponents {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    (hne : (minlpDomain H Δ).Nonempty) :
    optMINLPVal H Δ = (feasibleComponents Δ H.activeComponents H.componentSubhypergraph).sup'
      (feasibleComponents_nonempty H.isComponentFamily_activeComponents hne)
      (fun c ↦ optMINLPVal (H.componentSubhypergraph c) Δ) :=
  optMINLPVal_eq_sup_components H.isComponentFamily_activeComponents hne

end ComponentDecomposition

end Papers.arxiv_2412_15776
