module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.MaxDegreeTwo
public import Papers.arxiv_2405_13363.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# `(2, 2)` Competition Graphs and Sharp Characterization

This module formalizes the Section 1 competition-graph background, degree bounds, and sharp
repaired characterization referenced in Choi, Chu, and Kim, *"Competition-common enemy graphs of
degree-bounded digraphs"* (`arXiv:2405.13363v1`), inside `namespace Papers.arxiv_2405_13363`,
under standard Lean axioms:

1. **Degree bound, edge bound, and counterexamples to the literal `thm:competition` statement**:
   `competitionGraph_degree_le_two`,
   `competitionGraph_ncard_edgeSet_le`, `theorem_competition_literal_claim`,
   `counterexample_cycleThree_sum_bot`, `counterexample_cycleThree_sum_bot_literal`, and
   `counterexample_cycleFour_sum_bot`.
2. **Sink-source gluing and path/cycle gadgets**:
   `glueOneSink`, `glueTwoSinks`, `pathOneSinkGadget`, and `cycleTwoSinkGadget`.
3. **Sharp `(2, 2)` competition-graph characterization**:
   `ValidTwoTwoCompetitionCondition`, `isAcyclicCompetitionGraph_two_two_iff`, and
   `not_forall_isAcyclicCompetitionGraph_iff_theorem_competition_literal_claim`.
-/

public section

namespace Papers.arxiv_2405_13363

open SimpleGraph

/-! ### 1. Degree Bound, Edge Bound, and Counterexamples to `thm:competition` -/

section DegreeAndEdgeBounds

variable {V : Type*}

/-- Every `(2, 2)`-degree-bounded digraph has maximum competition-graph degree at most `2`. -/
theorem competitionGraph_degree_le_two [Fintype V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (v : V) [DecidableRel D.competitionGraph.Adj] :
    D.competitionGraph.degree v ≤ 2 := by
  classical
  let S : Finset V := Finset.univ.filter fun x ↦ D.Adj v x
  let T : V → Finset V := fun x ↦ (Finset.univ.filter fun u ↦ D.Adj u x).erase v
  have hsub : D.competitionGraph.neighborFinset v ⊆ S.biUnion T := by
    intro u hu
    rw [mem_neighborFinset, Digraph.competitionGraph_adj] at hu
    obtain ⟨hne, x, hvx, hux⟩ := hu
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩⟩
  have hT : ∀ x ∈ S, (T x).card ≤ 1 := by
    intro x hx
    have hvx : D.Adj v x := (Finset.mem_filter.mp hx).2
    have hmem : v ∈ Finset.univ.filter fun u ↦ D.Adj u x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩
    have hcard : (Finset.univ.filter fun u ↦ D.Adj u x).card ≤ 2 := by
      simpa [Digraph.inDegree_eq_card_filter] using hD.inDegree_le x
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hS : S.card ≤ 2 := by
    simpa [S, Digraph.outDegree_eq_card_filter] using hD.outDegree_le v
  rw [← card_neighborFinset_eq_degree]
  calc
    (D.competitionGraph.neighborFinset v).card ≤ (S.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (T x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum hT
    _ = S.card := by simp
    _ ≤ 2 := hS

/-- Any finite acyclic `(2, 2)`-digraph on `V` has at most `Nat.card V - 2` edges in its
competition graph. -/
theorem competitionGraph_ncard_edgeSet_le [Finite V] {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) :
    D.competitionGraph.edgeSet.ncard ≤ Nat.card V - 2 := by
  have := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset]
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD.isAcyclic
  have hex : ∀ e ∈ D.competitionGraph.edgeFinset,
      ∃ x : V, ∃ u v : V, u ≠ v ∧ s(u, v) = e ∧ D.Adj u x ∧ D.Adj v x := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, Digraph.competitionGraph_adj] at he
      obtain ⟨hne, x, hux, hvx⟩ := he
      exact ⟨x, u, v, hne, rfl, hux, hvx⟩
  let witness : D.competitionGraph.edgeFinset → V := fun e ↦ Classical.choose (hex e.1 e.2)
  have hw_spec : ∀ e : D.competitionGraph.edgeFinset,
      ∃ u v : V, u ≠ v ∧ s(u, v) = e.1 ∧ D.Adj u (witness e) ∧ D.Adj v (witness e) :=
    fun e ↦ Classical.choose_spec (hex e.1 e.2)
  have hw_ge : ∀ e : D.competitionGraph.edgeFinset, 2 ≤ (σ (witness e)).val := by
    intro e
    obtain ⟨u, v, hne, -, hux, hvx⟩ := hw_spec e
    have h1 : (σ u).val < (σ (witness e)).val := hσ hux
    have h2 : (σ v).val < (σ (witness e)).val := hσ hvx
    have hne' : (σ u).val ≠ (σ v).val := fun h ↦ hne (σ.injective (Fin.ext h))
    omega
  have hw_inj : Function.Injective witness := by
    intro e₁ e₂ heq
    obtain ⟨u₁, v₁, hne₁, hs₁, hu₁, hv₁⟩ := hw_spec e₁
    obtain ⟨u₂, v₂, hne₂, hs₂, hu₂, hv₂⟩ := hw_spec e₂
    rw [heq] at hu₁ hv₁
    let x := witness e₂
    have hfin : (D.inNeighborSet x).Finite := hD.isDegreeBounded.inNeighborSet_finite x
    have hcard : (D.inNeighborSet x).ncard ≤ 2 := hD.isDegreeBounded.ncard_inNeighborSet_le x
    have hmem : ∀ w ∈ D.inNeighborSet x, w = u₁ ∨ w = v₁ := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have hsub : insert w ({u₁, v₁} : Set V) ⊆ D.inNeighborSet x := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hw
        · exact hu₁
        · exact hv₁
      have hnc : (insert w ({u₁, v₁} : Set V)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hnot.1, hnot.2]), Set.ncard_pair hne₁]
      have := (Set.ncard_le_ncard hsub hfin).trans hcard
      omega
    have h2u := hmem u₂ hu₂
    have h2v := hmem v₂ hv₂
    apply Subtype.ext
    rw [← hs₁, ← hs₂]
    rcases h2u with rfl | rfl <;> rcases h2v with rfl | rfl
    · exact (hne₂ rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne₂ rfl).elim
  let target := {k : Fin (Fintype.card V) // 2 ≤ k.val}
  let φ : D.competitionGraph.edgeFinset → target := fun e ↦ ⟨σ (witness e), hw_ge e⟩
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ h
    exact hw_inj (σ.injective (congrArg Subtype.val h))
  have hle : D.competitionGraph.edgeFinset.card ≤ Fintype.card target :=
    (Fintype.card_coe _).symm.trans_le (Fintype.card_le_of_injective φ hφ_inj)
  have htarget : target ≃ Fin (Fintype.card V - 2) :=
    { toFun := fun k ↦ ⟨k.1.val - 2, by have := k.1.isLt; have := k.2; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 2, by have := j.isLt; omega⟩, by simp⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext (by dsimp; have := k.2; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  exact hle.trans (by rw [Fintype.card_congr htarget, Fintype.card_fin])

end DegreeAndEdgeBounds

section LiteralClaimAndCounterexamples

/-- Literal compiled claim of `thm:competition` (`\cite{Hefner1991ic}`, `main.tex:205–207`). -/
def theorem_competition_literal_claim {V : Type*} (G : SimpleGraph V) : Prop :=
  PathOrCycleComponents G ∧
    (@ite Prop (∀ c : G.ConnectedComponent, ∃ n, 3 < n ∧
      Nonempty (c.toSimpleGraph ≃g cycleGraph n)) (Classical.propDecidable _)
      (2 ≤ isolatedCount G) (1 ≤ isolatedCount G))

lemma theorem_competition_literal_claim_def {V : Type*} (G : SimpleGraph V) :
    theorem_competition_literal_claim G =
      (PathOrCycleComponents G ∧
        (@ite Prop (∀ c : G.ConnectedComponent, ∃ n, 3 < n ∧
          Nonempty (c.toSimpleGraph ≃g cycleGraph n)) (Classical.propDecidable _)
          (2 ≤ isolatedCount G) (1 ≤ isolatedCount G))) := by
  rw [theorem_competition_literal_claim]

theorem theorem_competition_literal_claim_iff {V : Type*} {G : SimpleGraph V} :
    theorem_competition_literal_claim G ↔
      PathOrCycleComponents G ∧
        (@ite Prop (∀ c : G.ConnectedComponent, ∃ n, 3 < n ∧
          Nonempty (c.toSimpleGraph ≃g cycleGraph n)) (Classical.propDecidable _)
          (2 ≤ isolatedCount G) (1 ≤ isolatedCount G)) := by
  rw [theorem_competition_literal_claim]

private lemma isolatedCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    isolatedCount (cycleGraph n) = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [isolatedCount_def]
  have hempty : IsEmpty {v : Fin n // (cycleGraph n).IsIsolated v} := ⟨fun ⟨v, hv⟩ ↦
    hv (v + 1) (TauCeti.cycleGraph_adj_add_one hn v)⟩
  exact Nat.card_of_isEmpty

private lemma isolatedCount_cycleGraph_sum_bot {n : ℕ} (hn : 3 ≤ n) :
    isolatedCount (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 1))) = 1 := by
  rw [isolatedCount_sum, isolatedCount_cycleGraph hn, isolatedCount_bot, Nat.card_fin]

private lemma theorem_competition_literal_claim_cycleGraph_sum_bot {n : ℕ} (hn : 3 ≤ n) :
    theorem_competition_literal_claim (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [theorem_competition_literal_claim_iff]
  refine ⟨pathOrCycleComponents_sum_iff.mpr
    ⟨pathOrCycleComponents_cycleGraph hn, pathOrCycleComponents_bot⟩, ?_⟩
  let G := cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 1))
  have hnot : ¬ ∀ c : G.ConnectedComponent, ∃ m, 3 < m ∧
      Nonempty (c.toSimpleGraph ≃g cycleGraph m) := by
    intro h
    let c := G.connectedComponentMk (.inr 0)
    have htriv : IsTrivialComp c :=
      isTrivialComp_mk_iff_isIsolated.mpr (isIsolated_sum_inr.mpr SimpleGraph.IsIsolated.bot)
    have hcard : Nat.card c = 1 := isTrivialComp_iff_natCard_eq_one.mp htriv
    obtain ⟨m, hm, ⟨e⟩⟩ := h c
    have hcm : Nat.card c = m := by simpa using Nat.card_congr e.toEquiv
    omega
  rw [@ite_eq_right _ (Classical.propDecidable _) hnot, isolatedCount_cycleGraph_sum_bot hn]

/-- Counterexample `C_3 ⊔ P_1` to the literal compiled statement of `thm:competition`. -/
theorem counterexample_cycleThree_sum_bot :
    ¬ (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).IsAcyclicCompetitionGraph 2 2 ∧
      PathOrCycleComponents (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) ∧
      isolatedCount (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) = 1 := by
  refine ⟨?_, ?_, isolatedCount_cycleGraph_sum_bot (by omega)⟩
  · intro hcomp
    obtain ⟨D, hD, hG⟩ := isAcyclicCompetitionGraph_iff.mp hcomp
    have hle := competitionGraph_ncard_edgeSet_le hD
    rw [hG, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hle
    let G := cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))
    let S : Finset (Sym2 (Fin 3 ⊕ Fin 1)) :=
      {s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inl 0)}
    have hS_sub : (S : Set (Sym2 (Fin 3 ⊕ Fin 1))) ⊆ G.edgeSet := by
      intro e he
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;>
        exact (G.mem_edgeSet).mpr (sum_adj_inl.mpr (by decide))
    have hS_card : S.card = 3 := by decide
    have h3 : 3 ≤ (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet.ncard := by
      calc 3 = S.card := hS_card.symm
        _ = (S : Set (Sym2 (Fin 3 ⊕ Fin 1))).ncard := (Set.ncard_coe_finset S).symm
        _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hS_sub (Set.toFinite _)
    omega
  · exact pathOrCycleComponents_sum_iff.mpr
      ⟨pathOrCycleComponents_cycleGraph (by omega), pathOrCycleComponents_bot⟩

/-- `C_3 ⊔ P_1` satisfies `theorem_competition_literal_claim` while failing `(2, 2)`
competition-graph realizability. -/
theorem counterexample_cycleThree_sum_bot_literal :
    ¬ (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).IsAcyclicCompetitionGraph 2 2 ∧
      theorem_competition_literal_claim (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  ⟨counterexample_cycleThree_sum_bot.1,
    theorem_competition_literal_claim_cycleGraph_sum_bot (by omega)⟩

/-- Counterexample `C_4 ⊔ P_1` to the literal compiled statement of `thm:competition`. -/
theorem counterexample_cycleFour_sum_bot :
    ¬ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).IsAcyclicCompetitionGraph 2 2 ∧
      theorem_competition_literal_claim (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  refine ⟨?_, theorem_competition_literal_claim_cycleGraph_sum_bot (by omega)⟩
  intro hcomp
  obtain ⟨D, hD, hG⟩ := isAcyclicCompetitionGraph_iff.mp hcomp
  have hle := competitionGraph_ncard_edgeSet_le hD
  rw [hG, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hle
  let G := cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))
  let S : Finset (Sym2 (Fin 4 ⊕ Fin 1)) :=
    {s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inl 3), s(.inl 3, .inl 0)}
  have hS_sub : (S : Set (Sym2 (Fin 4 ⊕ Fin 1))) ⊆ G.edgeSet := by
    intro e he
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact (G.mem_edgeSet).mpr (sum_adj_inl.mpr (by decide))
  have hS_card : S.card = 4 := by decide
  have h4 : 4 ≤ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet.ncard := by
    calc 4 = S.card := hS_card.symm
      _ = (S : Set (Sym2 (Fin 4 ⊕ Fin 1))).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hS_sub (Set.toFinite _)
  omega

end LiteralClaimAndCounterexamples

/-! ### 2. Sink-Source Gluing Primitives and Path/Cycle Gadgets -/

section GluingAndGadgets

private noncomputable def glueMap {V₁ V₂ : Type*} (S₂ : Set V₂) (φ : S₂ → V₁) (v : V₂) :
    V₁ ⊕ {w : V₂ // w ∉ S₂} :=
  @dite _ (v ∈ S₂) (Classical.propDecidable _)
    (fun hv ↦ .inl (φ ⟨v, hv⟩)) (fun hv ↦ .inr ⟨v, hv⟩)

private lemma glueMap_of_mem {V₁ V₂ : Type*} {S₂ : Set V₂} {φ : S₂ → V₁}
    {v : V₂} (hv : v ∈ S₂) : glueMap S₂ φ v = .inl (φ ⟨v, hv⟩) :=
  dite_eq_left hv

private lemma glueMap_of_notMem {V₁ V₂ : Type*} {S₂ : Set V₂} {φ : S₂ → V₁}
    {v : V₂} (hv : v ∉ S₂) : glueMap S₂ φ v = .inr ⟨v, hv⟩ :=
  dite_eq_right hv

private lemma glueMap_injective {V₁ V₂ : Type*} {S₂ : Set V₂} {φ : S₂ → V₁}
    (hφ : Function.Injective φ) : Function.Injective (glueMap S₂ φ) := by
  intro v₁ v₂ h
  by_cases h1 : v₁ ∈ S₂ <;> by_cases h2 : v₂ ∈ S₂
  · rw [glueMap_of_mem h1, glueMap_of_mem h2] at h
    exact congrArg Subtype.val (hφ (Sum.inl.inj h))
  · rw [glueMap_of_mem h1, glueMap_of_notMem h2] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [glueMap_of_notMem h1, glueMap_of_mem h2] at h
    exact (Sum.inr_ne_inl h).elim
  · rw [glueMap_of_notMem h1, glueMap_of_notMem h2] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

private lemma glueMap_eq_inl_iff {V₁ V₂ : Type*} {S₂ : Set V₂} {φ : S₂ → V₁}
    {v : V₂} {u : V₁} :
    glueMap S₂ φ v = .inl u ↔ ∃ hv : v ∈ S₂, φ ⟨v, hv⟩ = u := by
  by_cases hv : v ∈ S₂
  · rw [glueMap_of_mem hv]
    exact ⟨fun h ↦ ⟨hv, Sum.inl.inj h⟩, fun ⟨_, h⟩ ↦ congrArg Sum.inl h⟩
  · rw [glueMap_of_notMem hv]
    exact ⟨fun h ↦ (Sum.inr_ne_inl h).elim, fun ⟨hv', _⟩ ↦ (hv hv').elim⟩

private noncomputable def glueAlongSinks {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (S₂ : Set V₂) (φ : S₂ → V₁) : Digraph (V₁ ⊕ {w : V₂ // w ∉ S₂}) where
  Adj x y :=
    (∃ u₁ u₂ : V₁, x = .inl u₁ ∧ y = .inl u₂ ∧ D₁.Adj u₁ u₂) ∨
      (∃ v₁ v₂ : V₂, x = glueMap S₂ φ v₁ ∧ y = glueMap S₂ φ v₂ ∧ D₂.Adj v₁ v₂)

private lemma glueAlongSinks_isAcyclic {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {S₂ : Set V₂} {φ : S₂ → V₁} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (hr : ∀ r ∈ S₂, D₂.IsSource r) : (glueAlongSinks D₁ D₂ S₂ φ).IsAcyclic := by
  let D := glueAlongSinks D₁ D₂ S₂ φ
  have hinl_step : ∀ a u₂, D.Adj a (.inl u₂) → ∃ u₁, a = .inl u₁ ∧ D₁.Adj u₁ u₂ := by
    rintro a u₂ (⟨u₁, u₂', ha, hy, hadj⟩ | ⟨v₁, v₂, ha, hy, hadj⟩)
    · obtain rfl := (Sum.inl.inj hy).symm
      exact ⟨u₁, ha, hadj⟩
    · obtain ⟨hv₂, _⟩ := glueMap_eq_inl_iff.mp hy.symm
      exact ((hr v₂ hv₂).not_adj v₁ hadj).elim
  have hinl_trans : ∀ a b, Relation.TransGen D.Adj a b →
      ∀ u₂, b = .inl u₂ → ∃ u₁, a = .inl u₁ ∧ Relation.TransGen D₁.Adj u₁ u₂ := by
    intro a b h
    induction h with
    | single hadj =>
      rintro u₂ rfl
      obtain ⟨u₁, rfl, h1⟩ := hinl_step _ _ hadj
      exact ⟨u₁, rfl, .single h1⟩
    | tail _ hstep ih =>
      rintro u₂ rfl
      obtain ⟨u', rfl, h1⟩ := hinl_step _ _ hstep
      obtain ⟨u₁, rfl, h2⟩ := ih _ rfl
      exact ⟨u₁, rfl, h2.tail h1⟩
  have hinr_step : ∀ v₁ b, D.Adj (.inr v₁) b →
      ∃ v₂ : {w : V₂ // w ∉ S₂}, b = .inr v₂ ∧ D₂.Adj v₁.1 v₂.1 := by
    rintro v₁ b (⟨u₁, _, ha, _, _⟩ | ⟨v₁', v₂', ha, rfl, hadj⟩)
    · exact (Sum.inr_ne_inl ha).elim
    · by_cases hv₁ : v₁' ∈ S₂
      · rw [glueMap_of_mem hv₁] at ha
        exact (Sum.inr_ne_inl ha).elim
      · rw [glueMap_of_notMem hv₁] at ha
        obtain rfl := (congrArg Subtype.val (Sum.inr.inj ha)).symm
        have hv₂ : v₂' ∉ S₂ := fun hmem ↦ (hr v₂' hmem).not_adj v₁.1 hadj
        exact ⟨⟨v₂', hv₂⟩, glueMap_of_notMem hv₂, hadj⟩
  have hinr_trans : ∀ v₁ b, Relation.TransGen D.Adj (.inr v₁) b →
      ∃ v₂ : {w : V₂ // w ∉ S₂}, b = .inr v₂ ∧ Relation.TransGen D₂.Adj v₁.1 v₂.1 := by
    intro v₁ b h
    induction h with
    | single hadj =>
      obtain ⟨v₂, rfl, h2⟩ := hinr_step _ _ hadj
      exact ⟨v₂, rfl, .single h2⟩
    | tail _ hstep ih =>
      obtain ⟨v', rfl, h1⟩ := ih
      obtain ⟨v₂, rfl, h2⟩ := hinr_step _ _ hstep
      exact ⟨v₂, rfl, h1.tail h2⟩
  rw [Digraph.isAcyclic_iff]
  rintro (u | v) h
  · obtain ⟨u', hu', htr⟩ := hinl_trans _ _ h u rfl
    obtain rfl := (Sum.inl.inj hu').symm
    exact h₁.not_transGen_self _ htr
  · obtain ⟨v', hv', htr⟩ := hinr_trans _ _ h
    obtain rfl := (Sum.inr.inj hv').symm
    exact h₂.not_transGen_self _ htr

private lemma glueAlongSinks_isDegreeBounded {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {S₂ : Set V₂} {φ : S₂ → V₁} (hφ : Function.Injective φ)
    (h₁ : D₁.IsAcyclicDegreeBounded 2 2) (h₂ : D₂.IsAcyclicDegreeBounded 2 2)
    (hs : ∀ r : S₂, D₁.IsSink (φ r)) (hr : ∀ r ∈ S₂, D₂.IsSource r) :
    (glueAlongSinks D₁ D₂ S₂ φ).IsDegreeBounded 2 2 := by
  classical
  let D := glueAlongSinks D₁ D₂ S₂ φ
  have hacyc : D.IsAcyclic := glueAlongSinks_isAcyclic h₁.isAcyclic h₂.isAcyclic hr
  rw [Digraph.isDegreeBounded_iff]
  refine ⟨hacyc.isLoopless, fun x ↦ ?_⟩
  have hglue_inj := glueMap_injective hφ
  rcases x with u | ⟨v, hv⟩
  · have hin_sub : D.inNeighborSet (.inl u) ⊆ Sum.inl '' D₁.inNeighborSet u := by
      rintro y (⟨u₁, u₂, rfl, hy, hadj⟩ | ⟨v₁, v₂, _, hy, hadj⟩)
      · obtain rfl := Sum.inl.inj hy
        exact ⟨u₁, hadj, rfl⟩
      · obtain ⟨hv₂, _⟩ := glueMap_eq_inl_iff.mp hy.symm
        exact ((hr v₂ hv₂).not_adj v₁ hadj).elim
    have hin_fin : (D.inNeighborSet (.inl u)).Finite :=
      ((h₁.isDegreeBounded.inNeighborSet_finite u).image Sum.inl).subset hin_sub
    have hin_card : (D.inNeighborSet (.inl u)).ncard ≤ 2 := by
      calc (D.inNeighborSet (.inl u)).ncard
          ≤ (Sum.inl '' D₁.inNeighborSet u).ncard :=
            Set.ncard_le_ncard hin_sub ((h₁.isDegreeBounded.inNeighborSet_finite u).image Sum.inl)
        _ = (D₁.inNeighborSet u).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
        _ ≤ 2 := h₁.isDegreeBounded.ncard_inNeighborSet_le u
    by_cases hmem : ∃ r : S₂, φ r = u
    · obtain ⟨r, rfl⟩ := hmem
      have hout_sub : D.outNeighborSet (.inl (φ r)) ⊆ glueMap S₂ φ '' D₂.outNeighborSet r.1 := by
        rintro y (⟨u₁, _, hx, _, hadj⟩ | ⟨v₁, v₂, hx, rfl, hadj⟩)
        · obtain rfl := Sum.inl.inj hx
          exact ((hs r).not_adj _ hadj).elim
        · obtain ⟨hv₁, hφv₁⟩ := glueMap_eq_inl_iff.mp hx.symm
          obtain rfl : (⟨v₁, hv₁⟩ : S₂) = r := hφ hφv₁
          exact ⟨v₂, hadj, rfl⟩
      have hout_fin : (D.outNeighborSet (.inl (φ r))).Finite :=
        ((h₂.isDegreeBounded.outNeighborSet_finite r.1).image _).subset hout_sub
      have hout_card : (D.outNeighborSet (.inl (φ r))).ncard ≤ 2 := by
        calc (D.outNeighborSet (.inl (φ r))).ncard
            ≤ (glueMap S₂ φ '' D₂.outNeighborSet r.1).ncard :=
              Set.ncard_le_ncard hout_sub
                ((h₂.isDegreeBounded.outNeighborSet_finite r.1).image _)
          _ = (D₂.outNeighborSet r.1).ncard := Set.ncard_image_of_injective _ hglue_inj
          _ ≤ 2 := h₂.isDegreeBounded.ncard_outNeighborSet_le r.1
      exact ⟨hin_fin, hin_card, hout_fin, hout_card⟩
    · have hout_sub : D.outNeighborSet (.inl u) ⊆ Sum.inl '' D₁.outNeighborSet u := by
        rintro y (⟨u₁, u₂, hx, rfl, hadj⟩ | ⟨v₁, _, hx, _, _⟩)
        · obtain rfl := Sum.inl.inj hx
          exact ⟨u₂, hadj, rfl⟩
        · obtain ⟨hv₁, hφv₁⟩ := glueMap_eq_inl_iff.mp hx.symm
          exact (hmem ⟨⟨v₁, hv₁⟩, hφv₁⟩).elim
      have hout_fin : (D.outNeighborSet (.inl u)).Finite :=
        ((h₁.isDegreeBounded.outNeighborSet_finite u).image Sum.inl).subset hout_sub
      have hout_card : (D.outNeighborSet (.inl u)).ncard ≤ 2 := by
        calc (D.outNeighborSet (.inl u)).ncard
            ≤ (Sum.inl '' D₁.outNeighborSet u).ncard :=
              Set.ncard_le_ncard hout_sub
                ((h₁.isDegreeBounded.outNeighborSet_finite u).image Sum.inl)
          _ = (D₁.outNeighborSet u).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
          _ ≤ 2 := h₁.isDegreeBounded.ncard_outNeighborSet_le u
      exact ⟨hin_fin, hin_card, hout_fin, hout_card⟩
  · have hin_sub : D.inNeighborSet (.inr ⟨v, hv⟩) ⊆ glueMap S₂ φ '' D₂.inNeighborSet v := by
      rintro y (⟨_, _, _, hy, _⟩ | ⟨v₁, v₂, rfl, hy, hadj⟩)
      · exact (Sum.inr_ne_inl hy).elim
      · have hgm : glueMap S₂ φ v = .inr ⟨v, hv⟩ := glueMap_of_notMem hv
        obtain rfl : v = v₂ := hglue_inj (hgm.trans hy)
        exact ⟨v₁, hadj, rfl⟩
    have hout_sub : D.outNeighborSet (.inr ⟨v, hv⟩) ⊆ glueMap S₂ φ '' D₂.outNeighborSet v := by
      rintro y (⟨_, _, hx, _, _⟩ | ⟨v₁, v₂, hx, rfl, hadj⟩)
      · exact (Sum.inr_ne_inl hx).elim
      · have hgm : glueMap S₂ φ v = .inr ⟨v, hv⟩ := glueMap_of_notMem hv
        obtain rfl : v = v₁ := hglue_inj (hgm.trans hx)
        exact ⟨v₂, hadj, rfl⟩
    refine ⟨((h₂.isDegreeBounded.inNeighborSet_finite v).image _).subset hin_sub, ?_,
      ((h₂.isDegreeBounded.outNeighborSet_finite v).image _).subset hout_sub, ?_⟩
    · calc (D.inNeighborSet (.inr ⟨v, hv⟩)).ncard
          ≤ (glueMap S₂ φ '' D₂.inNeighborSet v).ncard :=
            Set.ncard_le_ncard hin_sub ((h₂.isDegreeBounded.inNeighborSet_finite v).image _)
        _ = (D₂.inNeighborSet v).ncard := Set.ncard_image_of_injective _ hglue_inj
        _ ≤ 2 := h₂.isDegreeBounded.ncard_inNeighborSet_le v
    · calc (D.outNeighborSet (.inr ⟨v, hv⟩)).ncard
          ≤ (glueMap S₂ φ '' D₂.outNeighborSet v).ncard :=
            Set.ncard_le_ncard hout_sub ((h₂.isDegreeBounded.outNeighborSet_finite v).image _)
        _ = (D₂.outNeighborSet v).ncard := Set.ncard_image_of_injective _ hglue_inj
        _ ≤ 2 := h₂.isDegreeBounded.ncard_outNeighborSet_le v

private lemma glueAlongSinks_isSource_inl {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {S₂ : Set V₂} {φ : S₂ → V₁} (hr : ∀ r ∈ S₂, D₂.IsSource r) {u : V₁}
    (hu : D₁.IsSource u) : (glueAlongSinks D₁ D₂ S₂ φ).IsSource (.inl u) := by
  rw [Digraph.isSource_iff]
  rintro y (⟨u₁, u₂, _, hy, hadj⟩ | ⟨v₁, v₂, _, hy, hadj⟩)
  · obtain rfl := Sum.inl.inj hy
    exact hu.not_adj u₁ hadj
  · obtain ⟨hv₂, _⟩ := glueMap_eq_inl_iff.mp hy.symm
    exact (hr v₂ hv₂).not_adj v₁ hadj

private noncomputable def glueAlongSinksCompetitionIso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} {S₂ : Set V₂} {φ : S₂ → V₁} (hφ : Function.Injective φ)
    (hs : ∀ r : S₂, D₁.IsSink (φ r)) (hr : ∀ r ∈ S₂, D₂.IsSource r) :
    ((D₁.competitionGraph.induce (Set.range φ)ᶜ) ⊕g D₂.competitionGraph) ≃g
      (glueAlongSinks D₁ D₂ S₂ φ).competitionGraph := by
  classical
  let D := glueAlongSinks D₁ D₂ S₂ φ
  have hglue_inj := glueMap_injective hφ
  let fwd : {u : V₁ // u ∉ Set.range φ} ⊕ V₂ → V₁ ⊕ {w : V₂ // w ∉ S₂} :=
    Sum.elim (fun u ↦ .inl u.1) (glueMap S₂ φ)
  have hfwd_inj : Function.Injective fwd := by
    rintro (⟨u₁, hu₁⟩ | v₁) (⟨u₂, hu₂⟩ | v₂) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · obtain ⟨r, hφr⟩ := glueMap_eq_inl_iff.mp h.symm
      exact (hu₁ ⟨⟨_, r⟩, hφr⟩).elim
    · obtain ⟨r, hφr⟩ := glueMap_eq_inl_iff.mp h
      exact (hu₂ ⟨⟨_, r⟩, hφr⟩).elim
    · exact congrArg Sum.inr (hglue_inj h)
  have hfwd_surj : Function.Surjective fwd := by
    rintro (u | ⟨v, hv⟩)
    · by_cases h : u ∈ Set.range φ
      · obtain ⟨⟨r, hr'⟩, rfl⟩ := h
        exact ⟨.inr r, by simp [fwd, glueMap_of_mem hr']⟩
      · exact ⟨.inl ⟨u, h⟩, rfl⟩
    · exact ⟨.inr v, by simp [fwd, glueMap_of_notMem hv]⟩
  refine ⟨Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩, fun {a b} ↦ ?_⟩
  change D.competitionGraph.Adj (fwd a) (fwd b) ↔
    ((D₁.competitionGraph.induce (Set.range φ)ᶜ) ⊕g D₂.competitionGraph).Adj a b
  refine Iff.symm ?_
  constructor
  · intro hab
    rw [Digraph.competitionGraph_adj]
    refine ⟨fun h ↦ hab.ne (hfwd_inj h), ?_⟩
    rcases a with ⟨u₁, hu₁⟩ | v₁ <;> rcases b with ⟨u₂, hu₂⟩ | v₂
    · rw [sum_adj_inl, SimpleGraph.induce_adj, Digraph.competitionGraph_adj] at hab
      obtain ⟨_, z, h1, h2⟩ := hab
      exact ⟨.inl z, .inl ⟨u₁, z, rfl, rfl, h1⟩, .inl ⟨u₂, z, rfl, rfl, h2⟩⟩
    · exact (not_adj_sum_inl_inr _ _ hab).elim
    · exact (not_adj_sum_inl_inr _ _ hab.symm).elim
    · rw [sum_adj_inr, Digraph.competitionGraph_adj] at hab
      obtain ⟨_, z, h1, h2⟩ := hab
      exact ⟨glueMap S₂ φ z, .inr ⟨v₁, z, rfl, rfl, h1⟩, .inr ⟨v₂, z, rfl, rfl, h2⟩⟩
  · intro hab
    rw [Digraph.competitionGraph_adj] at hab
    obtain ⟨hne, z, hz1, hz2⟩ := hab
    have hne' : a ≠ b := fun h ↦ hne (congrArg fwd h)
    rcases hz1 with ⟨x₁, z₁, hx1, rfl, hx1z⟩ | ⟨y₁, z₂, hy1, rfl, hy1z⟩
    · rcases hz2 with ⟨x₂, z₁', hx2, hz', hx2z⟩ | ⟨y₂, z₂', _, hz', hy2z⟩
      · obtain rfl := Sum.inl.inj hz'
        have hx1_not : x₁ ∉ Set.range φ := by
          rintro ⟨r, rfl⟩; exact (hs r).not_adj z₁ hx1z
        have hx2_not : x₂ ∉ Set.range φ := by
          rintro ⟨r, rfl⟩; exact (hs r).not_adj z₁ hx2z
        have ha : a = .inl ⟨x₁, hx1_not⟩ := hfwd_inj hx1
        have hb : b = .inl ⟨x₂, hx2_not⟩ := hfwd_inj hx2
        rw [ha, hb, sum_adj_inl, SimpleGraph.induce_adj, Digraph.competitionGraph_adj]
        exact ⟨fun heq ↦ hne' (by rw [ha, hb, Subtype.ext heq]), z₁, hx1z, hx2z⟩
      · obtain ⟨hz2, _⟩ := glueMap_eq_inl_iff.mp hz'.symm
        exact ((hr z₂' hz2).not_adj y₂ hy2z).elim
    · have hz2_not : z₂ ∉ S₂ := fun hmem ↦ (hr z₂ hmem).not_adj y₁ hy1z
      have hgmz : glueMap S₂ φ z₂ = .inr ⟨z₂, hz2_not⟩ := glueMap_of_notMem hz2_not
      rcases hz2 with ⟨_, _, _, hz', _⟩ | ⟨y₂, z₂', hy2, hz', hy2z⟩
      · exact (Sum.inl_ne_inr (hz'.symm.trans hgmz)).elim
      · have hz2_eq : z₂' = z₂ := hglue_inj hz'.symm
        rw [hz2_eq] at hy2z
        have ha : a = .inr y₁ := by
          rcases a with ⟨u₁, hu₁⟩ | v₁'
          · obtain ⟨r, hφr⟩ := glueMap_eq_inl_iff.mp (hy1.symm : glueMap S₂ φ y₁ = .inl u₁)
            exact (hu₁ ⟨⟨_, r⟩, hφr⟩).elim
          · exact congrArg Sum.inr (hglue_inj hy1)
        have hb : b = .inr y₂ := by
          rcases b with ⟨u₂, hu₂⟩ | v₂'
          · obtain ⟨r, hφr⟩ := glueMap_eq_inl_iff.mp (hy2.symm : glueMap S₂ φ y₂ = .inl u₂)
            exact (hu₂ ⟨⟨_, r⟩, hφr⟩).elim
          · exact congrArg Sum.inr (hglue_inj hy2)
        rw [ha, hb, sum_adj_inr, Digraph.competitionGraph_adj]
        exact ⟨fun heq ↦ hne' (by rw [ha, hb, heq]), z₂, hy1z, hy2z⟩

/-- Gluing a sink `s₁` of `D₁` to a source `r₂` of `D₂`. -/
noncomputable def glueOneSink {V₁ V₂ : Type*} (D₁ : Digraph V₁) (s₁ : V₁)
    (D₂ : Digraph V₂) (r₂ : V₂) : Digraph (V₁ ⊕ {v : V₂ // v ≠ r₂}) :=
  glueAlongSinks D₁ D₂ {r₂} (fun _ ↦ s₁)

theorem glueOneSink_isAcyclicDegreeBounded {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ : V₁}
    {D₂ : Digraph V₂} {r₂ : V₂} (h₁ : D₁.IsAcyclicDegreeBounded 2 2)
    (h₂ : D₂.IsAcyclicDegreeBounded 2 2) (hs₁ : D₁.IsSink s₁) (hr₂ : D₂.IsSource r₂) :
    (glueOneSink D₁ s₁ D₂ r₂).IsAcyclicDegreeBounded 2 2 := by
  have hφ : Function.Injective (fun _ : ({r₂} : Set V₂) ↦ s₁) := fun a b _ ↦ by
    have ha := a.2; have hb := b.2
    simp only [Set.mem_singleton_iff] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  have hsr : ∀ r ∈ ({r₂} : Set V₂), D₂.IsSource r := by rintro r rfl; exact hr₂
  rw [Digraph.isAcyclicDegreeBounded_iff]
  exact ⟨glueAlongSinks_isAcyclic h₁.isAcyclic h₂.isAcyclic hsr,
    glueAlongSinks_isDegreeBounded hφ h₁ h₂ (fun _ ↦ hs₁) hsr⟩

theorem glueOneSink_isSource_inl {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ : V₁}
    {D₂ : Digraph V₂} {r₂ : V₂} (hr₂ : D₂.IsSource r₂) {u : V₁} (hu : D₁.IsSource u) :
    (glueOneSink D₁ s₁ D₂ r₂).IsSource (.inl u) :=
  glueAlongSinks_isSource_inl (by rintro r rfl; exact hr₂) hu

/-- Competition graph isomorphism for single-sink gluing `glueOneSink D₁ s₁ D₂ r₂`. -/
noncomputable def glueOneSinkCompetitionIso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ : V₁}
    {D₂ : Digraph V₂} {r₂ : V₂} (hs₁ : D₁.IsSink s₁) (hr₂ : D₂.IsSource r₂) :
    ((D₁.competitionGraph.induce {s₁}ᶜ) ⊕g D₂.competitionGraph) ≃g
      (glueOneSink D₁ s₁ D₂ r₂).competitionGraph := by
  have hφ : Function.Injective (fun _ : ({r₂} : Set V₂) ↦ s₁) := fun a b _ ↦ by
    have ha := a.2; have hb := b.2
    simp only [Set.mem_singleton_iff] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  have hrange : Set.range (fun _ : ({r₂} : Set V₂) ↦ s₁) = {s₁} := by
    ext x; simp [Set.mem_singleton_iff]
  have e₁ : D₁.competitionGraph.induce {s₁}ᶜ ≃g
      D₁.competitionGraph.induce (Set.range (fun _ : ({r₂} : Set V₂) ↦ s₁))ᶜ :=
    { toEquiv := Equiv.subtypeEquivRight fun x ↦ by rw [hrange]
      map_rel_iff' := .rfl }
  have eSum : ((D₁.competitionGraph.induce {s₁}ᶜ) ⊕g D₂.competitionGraph) ≃g
      ((D₁.competitionGraph.induce (Set.range (fun _ : ({r₂} : Set V₂) ↦ s₁))ᶜ) ⊕g
        D₂.competitionGraph) :=
    { toEquiv := Equiv.sumCongr e₁.toEquiv (Equiv.refl _)
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · simp only [sum_adj_inl]; exact e₁.map_rel_iff
        all_goals simp [sum_adj] }
  exact eSum.trans (glueAlongSinksCompetitionIso hφ (fun _ ↦ hs₁)
    (by rintro r rfl; exact hr₂))

/-- Gluing two distinct sinks `s₁ ≠ s₁'` of `D₁` to two distinct sources `r₂ ≠ r₂'` of `D₂`. -/
noncomputable def glueTwoSinks {V₁ V₂ : Type*} (D₁ : Digraph V₁) (s₁ s₁' : V₁)
    (D₂ : Digraph V₂) (r₂ r₂' : V₂) :
    Digraph (V₁ ⊕ {v : V₂ // v ∉ ({r₂, r₂'} : Set V₂)}) := by
  classical exact glueAlongSinks D₁ D₂ {r₂, r₂'} (fun v ↦ if v.1 = r₂ then s₁ else s₁')

theorem glueTwoSinks_isAcyclicDegreeBounded {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ s₁' : V₁}
    {D₂ : Digraph V₂} {r₂ r₂' : V₂} (hs_ne : s₁ ≠ s₁') (h₁ : D₁.IsAcyclicDegreeBounded 2 2)
    (h₂ : D₂.IsAcyclicDegreeBounded 2 2) (hs₁ : D₁.IsSink s₁) (hs₁' : D₁.IsSink s₁')
    (hr₂ : D₂.IsSource r₂) (hr₂' : D₂.IsSource r₂') :
    (glueTwoSinks D₁ s₁ s₁' D₂ r₂ r₂').IsAcyclicDegreeBounded 2 2 := by
  classical
  let φ : ({r₂, r₂'} : Set V₂) → V₁ := fun v ↦ if v.1 = r₂ then s₁ else s₁'
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exact (hs_ne h).elim
    · exact (hs_ne h.symm).elim
    · have ha' : a = r₂' := (ha).resolve_left h1
      have hb' : b = r₂' := (hb).resolve_left h2
      exact Subtype.ext (ha'.trans hb'.symm)
  have hsr : ∀ r ∈ ({r₂, r₂'} : Set V₂), D₂.IsSource r := by
    rintro r (rfl | rfl) <;> assumption
  have hsk : ∀ r : ({r₂, r₂'} : Set V₂), D₁.IsSink (φ r) := fun r ↦ by
    dsimp [φ]; split_ifs <;> assumption
  rw [glueTwoSinks, Digraph.isAcyclicDegreeBounded_iff]
  exact ⟨glueAlongSinks_isAcyclic h₁.isAcyclic h₂.isAcyclic hsr,
    glueAlongSinks_isDegreeBounded hφ h₁ h₂ hsk hsr⟩

theorem glueTwoSinks_isSource_inl {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ s₁' : V₁}
    {D₂ : Digraph V₂} {r₂ r₂' : V₂} (hr₂ : D₂.IsSource r₂) (hr₂' : D₂.IsSource r₂')
    {u : V₁} (hu : D₁.IsSource u) :
    (glueTwoSinks D₁ s₁ s₁' D₂ r₂ r₂').IsSource (.inl u) := by
  classical
  exact glueAlongSinks_isSource_inl (by rintro r (rfl | rfl) <;> assumption) hu

/-- Competition graph isomorphism for two-sink gluing `glueTwoSinks D₁ s₁ s₁' D₂ r₂ r₂'`. -/
noncomputable def glueTwoSinksCompetitionIso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {s₁ s₁' : V₁}
    {D₂ : Digraph V₂} {r₂ r₂' : V₂} (hs_ne : s₁ ≠ s₁') (hr_ne : r₂ ≠ r₂')
    (hs₁ : D₁.IsSink s₁) (hs₁' : D₁.IsSink s₁') (hr₂ : D₂.IsSource r₂) (hr₂' : D₂.IsSource r₂') :
    ((D₁.competitionGraph.induce {s₁, s₁'}ᶜ) ⊕g D₂.competitionGraph) ≃g
      (glueTwoSinks D₁ s₁ s₁' D₂ r₂ r₂').competitionGraph := by
  classical
  let φ : ({r₂, r₂'} : Set V₂) → V₁ := fun v ↦ if v.1 = r₂ then s₁ else s₁'
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exact (hs_ne h).elim
    · exact (hs_ne h.symm).elim
    · exact Subtype.ext (((ha).resolve_left h1).trans ((hb).resolve_left h2).symm)
  have hrange : Set.range φ = {s₁, s₁'} := by
    ext x
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      dsimp [φ]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨r₂, .inl rfl⟩, by simp [φ]⟩
      · exact ⟨⟨r₂', .inr rfl⟩, by simp [φ, hr_ne.symm]⟩
  have e₁ : D₁.competitionGraph.induce {s₁, s₁'}ᶜ ≃g
      D₁.competitionGraph.induce (Set.range φ)ᶜ :=
    { toEquiv := Equiv.subtypeEquivRight fun x ↦ by rw [hrange]
      map_rel_iff' := .rfl }
  have eSum : ((D₁.competitionGraph.induce {s₁, s₁'}ᶜ) ⊕g D₂.competitionGraph) ≃g
      ((D₁.competitionGraph.induce (Set.range φ)ᶜ) ⊕g D₂.competitionGraph) :=
    { toEquiv := Equiv.sumCongr e₁.toEquiv (Equiv.refl _)
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · simp only [sum_adj_inl]; exact e₁.map_rel_iff
        all_goals simp [sum_adj] }
  have hsr : ∀ r ∈ ({r₂, r₂'} : Set V₂), D₂.IsSource r := by
    rintro r (rfl | rfl) <;> assumption
  have hsk : ∀ r : ({r₂, r₂'} : Set V₂), D₁.IsSink (φ r) := fun r ↦ by
    dsimp [φ]; split_ifs <;> assumption
  exact eSum.trans (glueAlongSinksCompetitionIso hφ hsk hsr)

/-- Standard one-sink acyclic `(2, 2)`-gadget on `Fin (m + 1)` realizing `P_m ⊔ P_1`. -/
def pathOneSinkGadget (m : ℕ) : Digraph (Fin (m + 1)) where
  Adj i j := 2 ≤ j.val ∧ (j.val = i.val + 1 ∨ j.val = i.val + 2)

@[simp] theorem pathOneSinkGadget_adj (m : ℕ) (i j : Fin (m + 1)) :
    (pathOneSinkGadget m).Adj i j ↔ 2 ≤ j.val ∧ (j.val = i.val + 1 ∨ j.val = i.val + 2) := .rfl

theorem pathOneSinkGadget_isAcyclicDegreeBounded (m : ℕ) :
    (pathOneSinkGadget m).IsAcyclicDegreeBounded 2 2 := by
  classical
  have hacyc : (pathOneSinkGadget m).IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ Fin.lt_def.mpr (by rw [pathOneSinkGadget_adj] at h; omega)⟩
  rw [Digraph.isAcyclicDegreeBounded_iff, Digraph.isDegreeBounded_iff_degree]
  refine ⟨hacyc, hacyc.isLoopless, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [Digraph.inDegree_eq_card_filter]
    let S : Finset (Fin (m + 1)) := {⟨v.val - 1, by omega⟩, ⟨v.val - 2, by omega⟩}
    have hsub : (Finset.univ.filter fun u ↦ (pathOneSinkGadget m).Adj u v) ⊆ S := by
      intro u hu
      rw [Finset.mem_filter, pathOneSinkGadget_adj] at hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Digraph.outDegree_eq_card_filter]
    let S : Finset (Fin (m + 1)) :=
      {⟨min m (v.val + 1), by omega⟩, ⟨min m (v.val + 2), by omega⟩}
    have hsub : (Finset.univ.filter fun w ↦ (pathOneSinkGadget m).Adj v w) ⊆ S := by
      intro w hw
      rw [Finset.mem_filter, pathOneSinkGadget_adj] at hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have := w.isLt
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem pathOneSinkGadget_isSource_zero (m : ℕ) :
    (pathOneSinkGadget m).IsSource 0 := by
  rw [Digraph.isSource_iff]
  intro u hu
  rw [pathOneSinkGadget_adj] at hu
  simp at hu

theorem pathOneSinkGadget_isSource_one {m : ℕ} (hm : 2 ≤ m) :
    (pathOneSinkGadget m).IsSource ⟨1, by omega⟩ := by
  rw [Digraph.isSource_iff]
  intro u hu
  rw [pathOneSinkGadget_adj] at hu
  simp at hu

theorem pathOneSinkGadget_isSink_last (m : ℕ) :
    (pathOneSinkGadget m).IsSink (Fin.last m) := by
  rw [Digraph.isSink_iff]
  intro w hw
  rw [pathOneSinkGadget_adj] at hw
  have := w.isLt
  simp only [Fin.val_last] at hw
  omega

private def pathOneSinkEquiv (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
  invFun := fun i ↦ if h : i.val < m then .inl ⟨i.val, h⟩ else .inr 0
  left_inv := by
    rintro (u | x1)
    · simp [u.isLt]
    · obtain rfl : x1 = 0 := Subsingleton.elim _ _
      simp
  right_inv := fun i ↦ by
    dsimp
    split_ifs with h
    · exact Fin.ext (by simp)
    · exact Fin.ext (by have := i.isLt; simp; omega)

/-- Competition graph of `pathOneSinkGadget m` is isomorphic to `pathGraph m ⊕g ⊥₁` for `2 ≤ m`. -/
def pathOneSinkGadgetCompetitionIso {m : ℕ} (_hm : 2 ≤ m) :
    (pathOneSinkGadget m).competitionGraph ≃g (pathGraph m ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  RelIso.symm
    ⟨pathOneSinkEquiv m, fun {x y} ↦ by
      rcases x with u | x1 <;> rcases y with v | y1
      · simp only [pathOneSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inl, sum_adj_inl, pathGraph_adj,
          Digraph.competitionGraph_adj, ne_eq, Fin.ext_iff, Fin.val_castSucc,
          pathOneSinkGadget_adj]
        refine Iff.symm ?_
        constructor
        · intro huv
          refine ⟨by omega, ⟨max u.val v.val + 1, by omega⟩, ?_, ?_⟩ <;> dsimp <;> omega
        · rintro ⟨hne, z, ⟨_, hz1⟩, ⟨_, hz2⟩⟩
          omega
      · simp only [pathOneSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, sum_adj,
          iff_false]
        exact fun h ↦
          (pathOneSinkGadget_isSink_last m).not_adj_competitionGraph u.castSucc h.symm
      · simp only [pathOneSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, sum_adj,
          iff_false]
        exact (pathOneSinkGadget_isSink_last m).not_adj_competitionGraph v.castSucc
      · obtain rfl : x1 = 0 := Subsingleton.elim _ _
        obtain rfl : y1 = 0 := Subsingleton.elim _ _
        simp [pathOneSinkEquiv, SimpleGraph.irrefl]⟩

private lemma pathOneSinkGadgetCompetitionIso_last {m : ℕ} (hm : 2 ≤ m) :
    pathOneSinkGadgetCompetitionIso hm (Fin.last m) = .inr 0 := by
  change (pathOneSinkEquiv m).symm (Fin.last m) = .inr 0
  simp [pathOneSinkEquiv]

/-- Standard two-sink acyclic `(2, 2)`-gadget on `Fin (m + 2)` realizing `C_m ⊔ 2 P_1`. -/
def cycleTwoSinkGadget (m : ℕ) : Digraph (Fin (m + 2)) where
  Adj i j :=
    (2 ≤ j.val ∧ j.val ≤ m ∧ (j.val = i.val + 1 ∨ j.val = i.val + 2)) ∨
      (j.val = m + 1 ∧ (i.val = 0 ∨ i.val = m - 1))

@[simp] theorem cycleTwoSinkGadget_adj (m : ℕ) (i j : Fin (m + 2)) :
    (cycleTwoSinkGadget m).Adj i j ↔
      (2 ≤ j.val ∧ j.val ≤ m ∧ (j.val = i.val + 1 ∨ j.val = i.val + 2)) ∨
        (j.val = m + 1 ∧ (i.val = 0 ∨ i.val = m - 1)) := .rfl

theorem cycleTwoSinkGadget_isAcyclicDegreeBounded {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).IsAcyclicDegreeBounded 2 2 := by
  classical
  have hacyc : (cycleTwoSinkGadget m).IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ Fin.lt_def.mpr (by rw [cycleTwoSinkGadget_adj] at h; omega)⟩
  rw [Digraph.isAcyclicDegreeBounded_iff, Digraph.isDegreeBounded_iff_degree]
  refine ⟨hacyc, hacyc.isLoopless, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [Digraph.inDegree_eq_card_filter]
    by_cases hv : v.val = m + 1
    · let S : Finset (Fin (m + 2)) := {⟨0, by omega⟩, ⟨m - 1, by omega⟩}
      have hsub : (Finset.univ.filter fun u ↦ (cycleTwoSinkGadget m).Adj u v) ⊆ S := by
        intro u hu
        rw [Finset.mem_filter, cycleTwoSinkGadget_adj] at hu
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · let S : Finset (Fin (m + 2)) := {⟨v.val - 1, by omega⟩, ⟨v.val - 2, by omega⟩}
      have hsub : (Finset.univ.filter fun u ↦ (cycleTwoSinkGadget m).Adj u v) ⊆ S := by
        intro u hu
        rw [Finset.mem_filter, cycleTwoSinkGadget_adj] at hu
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Digraph.outDegree_eq_card_filter]
    by_cases hv0 : v.val = 0
    · let S : Finset (Fin (m + 2)) := {⟨2, by omega⟩, ⟨m + 1, by omega⟩}
      have hsub : (Finset.univ.filter fun w ↦ (cycleTwoSinkGadget m).Adj v w) ⊆ S := by
        intro w hw
        rw [Finset.mem_filter, cycleTwoSinkGadget_adj] at hw
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · by_cases hvm : v.val = m - 1
      · let S : Finset (Fin (m + 2)) := {⟨m, by omega⟩, ⟨m + 1, by omega⟩}
        have hsub : (Finset.univ.filter fun w ↦ (cycleTwoSinkGadget m).Adj v w) ⊆ S := by
          intro w hw
          rw [Finset.mem_filter, cycleTwoSinkGadget_adj] at hw
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · let S : Finset (Fin (m + 2)) :=
          {⟨min m (v.val + 1), by omega⟩, ⟨min m (v.val + 2), by omega⟩}
        have hsub : (Finset.univ.filter fun w ↦ (cycleTwoSinkGadget m).Adj v w) ⊆ S := by
          intro w hw
          rw [Finset.mem_filter, cycleTwoSinkGadget_adj] at hw
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem cycleTwoSinkGadget_isSource_zero {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).IsSource 0 := by
  rw [Digraph.isSource_iff]
  intro u hu
  rw [cycleTwoSinkGadget_adj] at hu
  have h0 : (0 : Fin (m + 2)).val = 0 := rfl
  omega

theorem cycleTwoSinkGadget_isSource_one {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).IsSource ⟨1, by omega⟩ := by
  rw [Digraph.isSource_iff]
  intro u hu
  rw [cycleTwoSinkGadget_adj] at hu
  simp at hu
  omega

theorem cycleTwoSinkGadget_isSink_m {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).IsSink ⟨m, by omega⟩ := by
  rw [Digraph.isSink_iff]
  intro w hw
  rw [cycleTwoSinkGadget_adj] at hw
  dsimp at hw
  omega

theorem cycleTwoSinkGadget_isSink_last {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).IsSink ⟨m + 1, by omega⟩ := by
  rw [Digraph.isSink_iff]
  intro w hw
  rw [cycleTwoSinkGadget_adj] at hw
  have := w.isLt
  dsimp at hw
  omega

private lemma cycleGraph_adj_iff_val {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = m - 1) ∨ (u.val = m - 1 ∧ v.val = 0) := by
  have : NeZero m := ⟨by omega⟩
  have h1 : (cycleGraph m).Adj u v ↔ v = u + 1 ∨ u = v + 1 :=
    ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ h.elim
      (fun hv ↦ hv ▸ TauCeti.cycleGraph_adj_add_one hm u)
      (fun hu ↦ by rw [hu]; exact (TauCeti.cycleGraph_adj_add_one hm v).symm)⟩
  rw [h1]
  have hadd : ∀ a b : Fin m, b = a + 1 ↔ a.val + 1 = b.val ∨ (a.val = m - 1 ∧ b.val = 0) := by
    intro a b
    rw [Fin.ext_iff, Fin.val_add]
    have ha := a.isLt
    have hb := b.isLt
    have h1m : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [h1m]
    by_cases ham : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt ham]; omega
    · have : a.val = m - 1 := by omega
      rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]; omega
  rw [hadd u v, hadd v u]
  tauto

private def cycleTwoSinkEquiv (m : ℕ) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨m + j.val, by omega⟩)
  invFun := fun i ↦ if h : i.val < m then .inl ⟨i.val, h⟩
    else .inr ⟨i.val - m, by have := i.isLt; omega⟩
  left_inv := by
    rintro (u | v)
    · simp [u.isLt]
    · simp [show ¬ m + v.val < m by omega]
  right_inv := fun i ↦ by
    dsimp
    split_ifs with h
    · exact Fin.ext (by simp)
    · exact Fin.ext (by have := i.isLt; simp; omega)

/-- Competition graph of `cycleTwoSinkGadget m` is isomorphic to `cycleGraph m ⊕g ⊥₂` for
`3 ≤ m`. -/
def cycleTwoSinkGadgetCompetitionIso {m : ℕ} (hm : 3 ≤ m) :
    (cycleTwoSinkGadget m).competitionGraph ≃g (cycleGraph m ⊕g (⊥ : SimpleGraph (Fin 2))) :=
  RelIso.symm
    ⟨cycleTwoSinkEquiv m, fun {x y} ↦ by
      rcases x with u | x2 <;> rcases y with v | y2
      · simp only [cycleTwoSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inl, sum_adj_inl,
          cycleGraph_adj_iff_val hm, Digraph.competitionGraph_adj, ne_eq, Fin.ext_iff,
          cycleTwoSinkGadget_adj]
        refine Iff.symm ?_
        constructor
        · intro huv
          refine ⟨by omega, ?_⟩
          rcases huv with h | h | ⟨hu0, hvm⟩ | ⟨hum, hv0⟩
          · refine ⟨⟨max u.val v.val + 1, by omega⟩, .inl ?_, .inl ?_⟩ <;> dsimp <;> omega
          · refine ⟨⟨max u.val v.val + 1, by omega⟩, .inl ?_, .inl ?_⟩ <;> dsimp <;> omega
          · refine ⟨⟨m + 1, by omega⟩, .inr ⟨rfl, .inl hu0⟩, .inr ⟨rfl, .inr hvm⟩⟩
          · refine ⟨⟨m + 1, by omega⟩, .inr ⟨rfl, .inr hum⟩, .inr ⟨rfl, .inl hv0⟩⟩
        · rintro ⟨hne, z, hz1, hz2⟩
          have hu := u.isLt
          have hv := v.isLt
          omega
      · simp only [cycleTwoSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, sum_adj,
          iff_false]
        intro h
        fin_cases y2
        · exact (cycleTwoSinkGadget_isSink_m hm).not_adj_competitionGraph _ h.symm
        · exact (cycleTwoSinkGadget_isSink_last hm).not_adj_competitionGraph _ h.symm
      · simp only [cycleTwoSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, sum_adj,
          iff_false]
        intro h
        fin_cases x2
        · exact (cycleTwoSinkGadget_isSink_m hm).not_adj_competitionGraph _ h
        · exact (cycleTwoSinkGadget_isSink_last hm).not_adj_competitionGraph _ h
      · simp only [cycleTwoSinkEquiv, Equiv.coe_fn_mk, Sum.elim_inr, sum_adj, bot_adj, iff_false]
        intro h
        fin_cases x2
        · exact (cycleTwoSinkGadget_isSink_m hm).not_adj_competitionGraph _ h
        · exact (cycleTwoSinkGadget_isSink_last hm).not_adj_competitionGraph _ h⟩

private lemma cycleTwoSinkGadgetCompetitionIso_m {m : ℕ} (hm : 3 ≤ m) :
    cycleTwoSinkGadgetCompetitionIso hm ⟨m, by omega⟩ = .inr 0 := by
  change (cycleTwoSinkEquiv m).symm ⟨m, by omega⟩ = .inr 0
  simp [cycleTwoSinkEquiv]

private lemma cycleTwoSinkGadgetCompetitionIso_last {m : ℕ} (hm : 3 ≤ m) :
    cycleTwoSinkGadgetCompetitionIso hm ⟨m + 1, by omega⟩ = .inr 1 := by
  change (cycleTwoSinkEquiv m).symm ⟨m + 1, by omega⟩ = .inr 1
  simp [cycleTwoSinkEquiv]

end GluingAndGadgets

/-! ### 3. Sharp Repaired `(2, 2)` Competition Graph Characterization -/

section RepairedCharacterization

variable {V : Type*}

/-- Sharp necessary and sufficient condition for finite `(2, 2)` competition graphs. -/
def ValidTwoTwoCompetitionCondition (G : SimpleGraph V) : Prop :=
  PathOrCycleComponents G ∧
    (Nonempty V → 1 ≤ isolatedCount G) ∧
    ((∃ c : G.ConnectedComponent, IsCycleComp c) →
      (∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c) →
      2 ≤ isolatedCount G)

lemma validTwoTwoCompetitionCondition_def (G : SimpleGraph V) :
    ValidTwoTwoCompetitionCondition G =
      (PathOrCycleComponents G ∧
        (Nonempty V → 1 ≤ isolatedCount G) ∧
        ((∃ c : G.ConnectedComponent, IsCycleComp c) →
          (∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c) →
          2 ≤ isolatedCount G)) := by
  rw [ValidTwoTwoCompetitionCondition]

theorem validTwoTwoCompetitionCondition_iff {G : SimpleGraph V} :
    ValidTwoTwoCompetitionCondition G ↔
      PathOrCycleComponents G ∧
        (Nonempty V → 1 ≤ isolatedCount G) ∧
        ((∃ c : G.ConnectedComponent, IsCycleComp c) →
          (∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c) →
          2 ≤ isolatedCount G) := by
  rw [ValidTwoTwoCompetitionCondition]

private lemma connectedComponent_degree_toSimpleGraph {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : c)
    [Fintype (c.toSimpleGraph.neighborSet v)] [Fintype (G.neighborSet v.val)] :
    c.toSimpleGraph.degree v = G.degree v.val := by
  rw [← c.toSimpleGraph.card_neighborSet_eq_degree v, ← G.card_neighborSet_eq_degree v.val]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, c.mem_supp_of_adj_mem_supp v.2 y.2⟩, y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma validTwoTwoCompetitionCondition_of_isAcyclicCompetitionGraph [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclicCompetitionGraph 2 2) :
    ValidTwoTwoCompetitionCondition G := by
  obtain ⟨D, hD, rfl⟩ := isAcyclicCompetitionGraph_iff.mp hG
  have := Fintype.ofFinite V
  classical
  rw [validTwoTwoCompetitionCondition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [pathOrCycleComponents_iff]
    exact fun c ↦ (forall_degree_le_two_iff_forall_connectedComponent.mp
      (fun v ↦ competitionGraph_degree_le_two hD.isDegreeBounded v) c).imp
      isPathComp_iff.mpr isCycleComp_iff.mpr
  · intro hne
    obtain ⟨s, hs⟩ := hD.isAcyclic.exists_isSink
    exact one_le_isolatedCount_of_exists ⟨s, hs.not_adj_competitionGraph⟩
  · rintro ⟨c₀, hc₀⟩ htriv
    obtain ⟨n₀, hn₀, ⟨e₀⟩⟩ := isCycleComp_iff.mp hc₀
    have hcard_ge : 3 ≤ Fintype.card V := by
      have h1 : n₀ = Nat.card c₀ := (Nat.card_fin n₀).symm.trans (Nat.card_congr e₀.toEquiv).symm
      have h2 : Nat.card c₀ ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      omega
    have hdeg_v : ∀ v : V, D.competitionGraph.degree v =
        if D.competitionGraph.IsIsolated v then 0 else 2 := by
      intro v
      split_ifs with hvis
      · rw [← card_neighborFinset_eq_degree]
        simp [Finset.eq_empty_of_forall_notMem fun w hw ↦
          hvis w ((mem_neighborFinset _ _ _).mp hw)]
      · let c := D.competitionGraph.connectedComponentMk v
        have : Fintype c := Fintype.ofFinite c
        have hc_not_triv : ¬ IsTrivialComp c := by rwa [isTrivialComp_mk_iff_isIsolated]
        have hc_deg : ∀ c' : D.competitionGraph.ConnectedComponent,
            IsPathComp c' ∨ IsCycleComp c' := fun c' ↦
          (forall_degree_le_two_iff_forall_connectedComponent.mp
            (fun u ↦ competitionGraph_degree_le_two hD.isDegreeBounded u) c').imp
            isPathComp_iff.mpr isCycleComp_iff.mpr
        have hc_cyc : IsCycleComp c := (hc_deg c).resolve_left fun hp ↦ hc_not_triv (htriv c hp)
        obtain ⟨m, hm, ⟨e⟩⟩ := isCycleComp_iff.mp hc_cyc
        let v' : c := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
        rw [← connectedComponent_degree_toSimpleGraph c v', ← e.degree_eq v']
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        exact cycleGraph_degree_three_le
    let I : Finset V := Finset.univ.filter fun v ↦ D.competitionGraph.IsIsolated v
    have hI_card : I.card = isolatedCount D.competitionGraph := by
      rw [isolatedCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hI_le : I.card ≤ Fintype.card V := (Finset.card_le_univ I).trans_eq (by simp)
    have hsum : ∑ v : V, D.competitionGraph.degree v = 2 * (Fintype.card V - I.card) := by
      calc ∑ v : V, D.competitionGraph.degree v
          = ∑ v : V, (if D.competitionGraph.IsIsolated v then 0 else 2) := by
              refine Finset.sum_congr rfl fun v _ ↦ hdeg_v v
        _ = ∑ v ∈ (Finset.univ \ I), 2 := by
              rw [← Finset.sum_sdiff (Finset.subset_univ I)]
              have hz : ∑ v ∈ I, (if D.competitionGraph.IsIsolated v then 0 else 2) = 0 :=
                Finset.sum_eq_zero fun v hv ↦ ite_eq_left_iff.mpr fun h ↦
                  absurd (Finset.mem_filter.mp hv).2 h
              have hnz : ∑ v ∈ Finset.univ \ I,
                  (if D.competitionGraph.IsIsolated v then 0 else 2) =
                  ∑ _v ∈ Finset.univ \ I, 2 := Finset.sum_congr rfl fun v hv ↦
                ite_eq_right_iff.mpr fun h ↦
                  absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (Finset.mem_sdiff.mp hv).2
              rw [hz, add_zero, hnz]
        _ = (Finset.univ \ I).card * 2 := Finset.sum_const _
        _ = 2 * (Fintype.card V - I.card) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, mul_comm]
    have hedge := D.competitionGraph.sum_degrees_eq_twice_card_edges
    rw [hsum] at hedge
    have hle := competitionGraph_ncard_edgeSet_le hD
    rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset] at hle
    omega

private lemma iso_component_sum_induce_compl (G : SimpleGraph V) (c : G.ConnectedComponent) :
    Nonempty (G ≃g (c.toSimpleGraph ⊕g G.induce c.suppᶜ)) := by
  classical
  refine ⟨⟨(Equiv.sumCompl (· ∈ c.supp)).symm, fun {u v} ↦ ?_⟩⟩
  have hmem : ∀ a b, G.Adj a b → (a ∈ c.supp ↔ b ∈ c.supp) := fun a b hab ↦
    ⟨fun ha ↦ c.mem_supp_of_adj_mem_supp ha hab, fun hb ↦ c.mem_supp_of_adj_mem_supp hb hab.symm⟩
  by_cases hu : u ∈ c.supp <;> by_cases hv : v ∈ c.supp
  · rw [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_pos hv, sum_adj_inl]; rfl
  · simp only [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_neg hv,
      sum_adj, false_iff]
    intro hadj
    exact hv ((hmem u v hadj).mp hu)
  · simp only [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_pos hv,
      sum_adj, false_iff]
    intro hadj
    exact hu ((hmem u v hadj).mpr hv)
  · rw [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_neg hv, sum_adj_inr]; rfl

private lemma componentCount_connected_eq_one {G : SimpleGraph V} (hG : G.Connected) :
    componentCount G = 1 := by
  rw [componentCount_def, Nat.card_eq_one_iff_unique]
  have : Subsingleton G.ConnectedComponent := ⟨fun a b ↦
    a.ind fun u ↦ b.ind fun v ↦ ConnectedComponent.eq.mpr (hG u v)⟩
  exact ⟨inferInstance, ⟨G.connectedComponentMk hG.nonempty.some⟩⟩

private lemma isolatedCount_eq_zero_of_connected_not_trivial {G : SimpleGraph V}
    (hconn : G.Connected) (htriv : ¬ Subsingleton V) : isolatedCount G = 0 := by
  rw [isolatedCount_def]
  have hempty : IsEmpty {v : V // G.IsIsolated v} := ⟨fun ⟨v, hv⟩ ↦ by
    apply htriv
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = v := by
      cases (hconn a v).some.reverse with
      | nil => rfl
      | cons hadj _ => exact False.elim (hv _ hadj)
    have hb : b = v := by
      cases (hconn b v).some.reverse with
      | nil => rfl
      | cons hadj _ => exact False.elim (hv _ hadj)
    exact ha.trans hb.symm⟩
  exact Nat.card_of_isEmpty

private lemma iso_induce_compl_singleton_of_sum_bot_one {W H : Type*}
    {G : SimpleGraph W} {K : SimpleGraph H} {s : W}
    (φ : G ≃g (K ⊕g (⊥ : SimpleGraph (Fin 1)))) (hs : φ s = .inr 0) :
    Nonempty (G.induce {s}ᶜ ≃g K) := by
  let toFun : {w : W // w ∉ ({s} : Set W)} → H := fun ⟨w, hw⟩ ↦
    match hφ : φ w with
    | .inl k => k
    | .inr j => False.elim (hw (φ.injective (hφ.trans (by rw [hs, Subsingleton.elim j 0]))))
  let invFun : H → {w : W // w ∉ ({s} : Set W)} := fun k ↦
    ⟨φ.symm (.inl k), fun h ↦ by
      have := congrArg φ h
      simp only [φ.apply_symm_apply, hs] at this
      exact Sum.inl_ne_inr this⟩
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨w, hw⟩
    apply Subtype.ext
    dsimp [toFun, invFun]
    split
    next k hk => rw [← hk, φ.symm_apply_apply]
    next j hj => exact False.elim (hw (φ.injective (hj.trans (by rw [hs, Subsingleton.elim j 0]))))
  · intro k
    dsimp [toFun, invFun]
    split
    next k' hk' => exact Sum.inl.inj (hk'.symm.trans (φ.apply_symm_apply (.inl k)))
    next j hj => exact False.elim (Sum.inl_ne_inr ((φ.apply_symm_apply (.inl k)).symm.trans hj))
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    dsimp [toFun]
    rw [SimpleGraph.induce_adj, ← φ.map_rel_iff]
    split
    next ku hku =>
      split
      next kv hkv => simp [hku, hkv, sum_adj]
      next j hj =>
        exact False.elim (hv (φ.injective (hj.trans (by rw [hs, Subsingleton.elim j 0]))))
    next j hj => exact False.elim (hu (φ.injective (hj.trans (by rw [hs, Subsingleton.elim j 0]))))

private lemma iso_induce_compl_pair_of_sum_bot_two {W H : Type*}
    {G : SimpleGraph W} {K : SimpleGraph H} {s₁ s₂ : W}
    (φ : G ≃g (K ⊕g (⊥ : SimpleGraph (Fin 2)))) (hs₁ : φ s₁ = .inr 0) (hs₂ : φ s₂ = .inr 1) :
    Nonempty (G.induce {s₁, s₂}ᶜ ≃g K) := by
  have hbad : ∀ {w : W}, w ∉ ({s₁, s₂} : Set W) → ∀ j : Fin 2, φ w ≠ .inr j := by
    intro w hw j h
    fin_cases j
    · exact hw (.inl (φ.injective (h.trans hs₁.symm)))
    · exact hw (.inr (φ.injective (h.trans hs₂.symm)))
  let toFun : {w : W // w ∉ ({s₁, s₂} : Set W)} → H := fun ⟨w, hw⟩ ↦
    match hφ : φ w with
    | .inl k => k
    | .inr j => False.elim (hbad hw j hφ)
  let invFun : H → {w : W // w ∉ ({s₁, s₂} : Set W)} := fun k ↦
    ⟨φ.symm (.inl k), by
      rintro (rfl | rfl)
      · exact Sum.inl_ne_inr ((φ.apply_symm_apply (.inl k)).symm.trans hs₁)
      · exact Sum.inl_ne_inr ((φ.apply_symm_apply (.inl k)).symm.trans hs₂)⟩
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨w, hw⟩
    apply Subtype.ext
    dsimp [toFun, invFun]
    split
    next k hk => rw [← hk, φ.symm_apply_apply]
    next j hj => exact False.elim (hbad hw j hj)
  · intro k
    dsimp [toFun, invFun]
    split
    next k' hk' => exact Sum.inl.inj (hk'.symm.trans (φ.apply_symm_apply (.inl k)))
    next j hj => exact False.elim (Sum.inl_ne_inr ((φ.apply_symm_apply (.inl k)).symm.trans hj))
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    dsimp [toFun]
    rw [SimpleGraph.induce_adj, ← φ.map_rel_iff]
    split
    next ku hku =>
      split
      next kv hkv => simp [hku, hkv, sum_adj]
      next j hj => exact False.elim (hbad hv j hj)
    next j hj => exact False.elim (hbad hu j hj)

private lemma iso_sum_congr {A B C D : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {H₁ : SimpleGraph C} {H₂ : SimpleGraph D} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    Nonempty ((G₁ ⊕g G₂) ≃g (H₁ ⊕g H₂)) :=
  ⟨⟨Equiv.sumCongr e₁.toEquiv e₂.toEquiv, by
    rintro (a | b) (a' | b') <;> simp [sum_adj, e₁.map_rel_iff, e₂.map_rel_iff]⟩⟩

private lemma iso_bot_fin {A : Type*} [Finite A] :
    Nonempty ((⊥ : SimpleGraph A) ≃g (⊥ : SimpleGraph (Fin (Nat.card A)))) := by
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact ⟨⟨Fintype.equivFin A, by simp⟩⟩

private lemma iso_bot_sum_bot_fin {a b : ℕ} :
    Nonempty (((⊥ : SimpleGraph (Fin a)) ⊕g (⊥ : SimpleGraph (Fin b))) ≃g
      (⊥ : SimpleGraph (Fin (a + b)))) :=
  ⟨⟨finSumFinEquiv, by rintro (x | x) (y | y) <;> simp [sum_adj]⟩⟩

private lemma iso_of_connected {A : Type*} {H : SimpleGraph A} (hH : H.Connected)
    (d : H.ConnectedComponent) : Nonempty (d.toSimpleGraph ≃g H) := by
  obtain ⟨w, rfl⟩ := d.exists_rep
  have hm : ∀ v, v ∈ H.connectedComponentMk w := fun v ↦ ConnectedComponent.eq.mpr (hH v w)
  exact ⟨⟨⟨Subtype.val, fun v ↦ ⟨v, hm v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ .rfl⟩⟩

private lemma iso_sum_assoc {A B C : Type*}
    (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) (G₃ : SimpleGraph C) :
    Nonempty (((G₁ ⊕g G₂) ⊕g G₃) ≃g (G₁ ⊕g (G₂ ⊕g G₃))) :=
  ⟨⟨Equiv.sumAssoc A B C, by rintro ((a | b) | c) ((a' | b') | c') <;> simp [sum_adj]⟩⟩

private lemma iso_bot_cast {a b : ℕ} (h : a = b) :
    Nonempty ((⊥ : SimpleGraph (Fin a)) ≃g (⊥ : SimpleGraph (Fin b))) := by
  subst h; exact ⟨Iso.refl⟩

private lemma isSource_sum_inl {A B : Type*} {D₁ : Digraph A} {D₂ : Digraph B}
    {u : A} (hu : D₁.IsSource u) : (D₁.sum D₂).IsSource (.inl u) := by
  rintro (a | b) h
  · exact hu a h
  · exact h

private lemma realize_valid_nontrivial : ∀ k : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    componentCount G ≤ k → G ≠ ⊥ → ValidTwoTwoCompetitionCondition G →
    ∃ (W : Type) (D : Digraph W), D.IsAcyclicDegreeBounded 2 2 ∧
      Nonempty (D.competitionGraph ≃g G) ∧
      ∃ r₁ r₂ : W, r₁ ≠ r₂ ∧ D.IsSource r₁ ∧ D.IsSource r₂ := by
  intro k
  induction k with
  | zero =>
    intro V _ G hk hne _
    exfalso
    have hnv : Nonempty V := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      exact hne (by ext u; exact (hem.false u).elim)
    have := componentCount_pos (G := G)
    omega
  | succ k ih =>
    intro V _ G hk hne hvalid
    have ⟨hPOC, hIso1, hIso2⟩ := validTwoTwoCompetitionCondition_iff.mp hvalid
    have hnonempty : Nonempty V := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      exact hne (by ext u; exact (hem.false u).elim)
    have hiso_ge1 : 1 ≤ isolatedCount G := hIso1 hnonempty
    by_cases hcyc_ex : ∃ c : G.ConnectedComponent, IsCycleComp c
    · obtain ⟨c, hc⟩ := hcyc_ex
      obtain ⟨m, hm, ⟨ec⟩⟩ := isCycleComp_iff.mp hc
      obtain ⟨e_split⟩ := iso_component_sum_induce_compl G c
      let G' := G.induce (c.suppᶜ : Set V)
      have hc_not_triv : ¬ IsTrivialComp c := fun ht ↦
        isPathComp_not_isCycleComp c ⟨ht.isPathComp, hc⟩
      have hc_conn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
      have hc_comp1 : componentCount c.toSimpleGraph = 1 :=
        componentCount_connected_eq_one hc_conn
      have hc_iso0 : isolatedCount c.toSimpleGraph = 0 :=
        isolatedCount_eq_zero_of_connected_not_trivial hc_conn
          (isTrivialComp_iff.not.mp hc_not_triv)
      have hcomp_eq : componentCount G = 1 + componentCount G' := by
        rw [Iso.componentCount_eq e_split, componentCount_sum, hc_comp1]
      have hiso_eq : isolatedCount G = isolatedCount G' := by
        rw [Iso.isolatedCount_eq e_split, isolatedCount_sum, hc_iso0, zero_add]
      have hPOC' : PathOrCycleComponents G' :=
        (pathOrCycleComponents_sum_iff.mp ((Iso.pathOrCycleComponents_iff e_split).mp hPOC)).2
      have htriv_all_paths : (∀ c' : G'.ConnectedComponent, IsPathComp c' → IsTrivialComp c') →
          ∀ d : G.ConnectedComponent, IsPathComp d → IsTrivialComp d := by
        intro hp' d hd
        let d' := e_split.connectedComponentEquiv d
        have hd' : IsPathComp d' := (Iso.isPathComp_iff e_split d).mpr hd
        obtain ⟨y, hy⟩ := (sumConnectedComponentEquiv c.toSimpleGraph G').symm.surjective d'
        rw [← hy] at hd'
        cases y with
        | inl c1 =>
          simp only [sumConnectedComponentEquiv_symm_inl, isPathComp_map_sumInl] at hd'
          obtain ⟨e1⟩ := iso_of_connected hc_conn c1
          have hc1_cyc : IsCycleComp c1 := isCycleComp_iff.mpr ⟨m, hm, ⟨e1.trans ec⟩⟩
          exact (isPathComp_not_isCycleComp c1 ⟨hd', hc1_cyc⟩).elim
        | inr c2 =>
          simp only [sumConnectedComponentEquiv_symm_inr, isPathComp_map_sumInr] at hd'
          have hc2 := hp' c2 hd'
          rw [← Iso.isTrivialComp_iff e_split d]
          change IsTrivialComp d'
          rw [← hy, sumConnectedComponentEquiv_symm_inr, isTrivialComp_map_sumInr]
          exact hc2
      have hvalid' : ValidTwoTwoCompetitionCondition G' := by
        rw [validTwoTwoCompetitionCondition_iff]
        refine ⟨hPOC', fun _ ↦ hiso_eq ▸ hiso_ge1, fun _ hpaths' ↦ ?_⟩
        rw [← hiso_eq]
        exact hIso2 ⟨c, hc⟩ (htriv_all_paths hpaths')
      by_cases hG'_bot : G' = ⊥
      · have hpaths' : ∀ c' : G'.ConnectedComponent, IsPathComp c' → IsTrivialComp c' := by
          intro c' _
          exact c'.ind fun x ↦ isTrivialComp_mk_iff_isIsolated.mpr (by
            rw [hG'_bot]; exact SimpleGraph.IsIsolated.bot)
        have hiso2 : 2 ≤ isolatedCount G' := hiso_eq ▸ hIso2 ⟨c, hc⟩ (htriv_all_paths hpaths')
        have hiso_bot : isolatedCount G' = Nat.card (c.suppᶜ : Set V) := by
          rw [hG'_bot, isolatedCount_bot]
        have hcard2 : 2 ≤ Nat.card (c.suppᶜ : Set V) := by omega
        let n := Nat.card (c.suppᶜ : Set V) - 2
        let D := (cycleTwoSinkGadget m).sum (⊥ : Digraph (Fin n))
        refine ⟨_, D, Digraph.isAcyclicDegreeBounded_sum_iff.mpr
          ⟨cycleTwoSinkGadget_isAcyclicDegreeBounded hm, Digraph.isAcyclicDegreeBounded_bot 2 2⟩,
          ?_, .inl 0, .inl ⟨1, by omega⟩, ?_,
          isSource_sum_inl (cycleTwoSinkGadget_isSource_zero hm),
          isSource_sum_inl (cycleTwoSinkGadget_isSource_one hm)⟩
        · have h1 : Nonempty (D.competitionGraph ≃g
              ((cycleGraph m ⊕g (⊥ : SimpleGraph (Fin 2))) ⊕g
                (⊥ : SimpleGraph (Fin n)))) := by
            rw [Digraph.competitionGraph_sum, Digraph.competitionGraph_bot]
            exact iso_sum_congr (cycleTwoSinkGadgetCompetitionIso hm) Iso.refl
          obtain ⟨e1⟩ := h1
          obtain ⟨e2⟩ := iso_sum_assoc (cycleGraph m) (⊥ : SimpleGraph (Fin 2))
            (⊥ : SimpleGraph (Fin n))
          obtain ⟨e3⟩ := iso_bot_sum_bot_fin (a := 2) (b := n)
          obtain ⟨e4⟩ := iso_bot_cast (show 2 + n = Nat.card (c.suppᶜ : Set V) by omega)
          obtain ⟨e5⟩ := iso_bot_fin (A := (c.suppᶜ : Set V))
          have eG' : (⊥ : SimpleGraph (c.suppᶜ : Set V)) ≃g G' := by rw [hG'_bot]
          obtain ⟨e6⟩ := iso_sum_congr ec.symm ((e3.trans e4).trans (e5.symm.trans eG'))
          exact ⟨((e1.trans e2).trans e6).trans e_split.symm⟩
        · intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          change 0 = 1 at hv
          omega
      · obtain ⟨W', D₂, hD₂, ⟨e₂⟩, r₁, r₂, hr_ne, hr₁, hr₂⟩ :=
          ih G' (by omega) hG'_bot hvalid'
        let s₁ : Fin (m + 2) := ⟨m, by omega⟩
        let s₂ : Fin (m + 2) := ⟨m + 1, by omega⟩
        have hs_ne : s₁ ≠ s₂ := by simp [s₁, s₂, Fin.ext_iff]
        let D := glueTwoSinks (cycleTwoSinkGadget m) s₁ s₂ D₂ r₁ r₂
        have hs₁ : (cycleTwoSinkGadget m).IsSink s₁ := cycleTwoSinkGadget_isSink_m hm
        have hs₂ : (cycleTwoSinkGadget m).IsSink s₂ := cycleTwoSinkGadget_isSink_last hm
        refine ⟨_, D, glueTwoSinks_isAcyclicDegreeBounded hs_ne
          (cycleTwoSinkGadget_isAcyclicDegreeBounded hm) hD₂ hs₁ hs₂ hr₁ hr₂,
          ?_, .inl 0, .inl ⟨1, by omega⟩, ?_,
          glueTwoSinks_isSource_inl hr₁ hr₂ (cycleTwoSinkGadget_isSource_zero hm),
          glueTwoSinks_isSource_inl hr₁ hr₂ (cycleTwoSinkGadget_isSource_one hm)⟩
        · obtain ⟨e_cyc⟩ := iso_induce_compl_pair_of_sum_bot_two
            (cycleTwoSinkGadgetCompetitionIso hm)
            (cycleTwoSinkGadgetCompetitionIso_m hm)
            (cycleTwoSinkGadgetCompetitionIso_last hm)
          have e_glue := glueTwoSinksCompetitionIso hs_ne hr_ne hs₁ hs₂ hr₁ hr₂
          obtain ⟨e_sum⟩ := iso_sum_congr (e_cyc.trans ec.symm) e₂
          exact ⟨(e_glue.symm.trans e_sum).trans e_split.symm⟩
        · intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          change 0 = 1 at hv
          omega
    · have hex_adj : ∃ u v : V, G.Adj u v := by
        by_contra h
        push Not at h
        exact hne (by ext a b; simp [h a b])
      obtain ⟨u, v, hadj⟩ := hex_adj
      let c := G.connectedComponentMk u
      have hc_not_triv : ¬ IsTrivialComp c := by
        rw [isTrivialComp_mk_iff_isIsolated]
        exact fun h ↦ h v hadj
      have hc : IsPathComp c := (pathOrCycleComponents_iff.mp hPOC c).resolve_right
        fun h ↦ hcyc_ex ⟨c, h⟩
      obtain ⟨m, hm1, ⟨ec⟩⟩ := isPathComp_iff.mp hc
      have hm : 2 ≤ m := by
        by_contra! hm_lt
        have hm_eq : m = 1 := by omega
        subst hm_eq
        exact hc_not_triv (isTrivialComp_iff_iso_pathGraph_one.mpr ⟨ec⟩)
      obtain ⟨e_split⟩ := iso_component_sum_induce_compl G c
      let G' := G.induce (c.suppᶜ : Set V)
      have hc_conn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
      have hc_comp1 : componentCount c.toSimpleGraph = 1 :=
        componentCount_connected_eq_one hc_conn
      have hc_iso0 : isolatedCount c.toSimpleGraph = 0 :=
        isolatedCount_eq_zero_of_connected_not_trivial hc_conn
          (isTrivialComp_iff.not.mp hc_not_triv)
      have hcomp_eq : componentCount G = 1 + componentCount G' := by
        rw [Iso.componentCount_eq e_split, componentCount_sum, hc_comp1]
      have hiso_eq : isolatedCount G = isolatedCount G' := by
        rw [Iso.isolatedCount_eq e_split, isolatedCount_sum, hc_iso0, zero_add]
      have hPOC' : PathOrCycleComponents G' :=
        (pathOrCycleComponents_sum_iff.mp ((Iso.pathOrCycleComponents_iff e_split).mp hPOC)).2
      have hcyc_none' : ¬ ∃ c' : G'.ConnectedComponent, IsCycleComp c' := by
        rintro ⟨c', hc'⟩
        let d' := (sumConnectedComponentEquiv c.toSimpleGraph G').symm (.inr c')
        let d := e_split.connectedComponentEquiv.symm d'
        have hd' : IsCycleComp d' := by
          simpa [d', sumConnectedComponentEquiv_symm_inr, isCycleComp_map_sumInr] using hc'
        have hd : IsCycleComp d := by
          rw [← Iso.isCycleComp_iff e_split d]
          simpa [d] using hd'
        exact hcyc_ex ⟨d, hd⟩
      have hvalid' : ValidTwoTwoCompetitionCondition G' := by
        rw [validTwoTwoCompetitionCondition_iff]
        exact ⟨hPOC', fun _ ↦ hiso_eq ▸ hiso_ge1, fun h _ ↦ (hcyc_none' h).elim⟩
      by_cases hG'_bot : G' = ⊥
      · have hiso_bot : isolatedCount G' = Nat.card (c.suppᶜ : Set V) := by
          rw [hG'_bot, isolatedCount_bot]
        have hcard1 : 1 ≤ Nat.card (c.suppᶜ : Set V) := by omega
        let n := Nat.card (c.suppᶜ : Set V) - 1
        let D := (pathOneSinkGadget m).sum (⊥ : Digraph (Fin n))
        refine ⟨_, D, Digraph.isAcyclicDegreeBounded_sum_iff.mpr
          ⟨pathOneSinkGadget_isAcyclicDegreeBounded m, Digraph.isAcyclicDegreeBounded_bot 2 2⟩,
          ?_, .inl 0, .inl ⟨1, by omega⟩, ?_,
          isSource_sum_inl (pathOneSinkGadget_isSource_zero m),
          isSource_sum_inl (pathOneSinkGadget_isSource_one hm)⟩
        · have h1 : Nonempty (D.competitionGraph ≃g
              ((pathGraph m ⊕g (⊥ : SimpleGraph (Fin 1))) ⊕g
                (⊥ : SimpleGraph (Fin n)))) := by
            rw [Digraph.competitionGraph_sum, Digraph.competitionGraph_bot]
            exact iso_sum_congr (pathOneSinkGadgetCompetitionIso hm) Iso.refl
          obtain ⟨e1⟩ := h1
          obtain ⟨e2⟩ := iso_sum_assoc (pathGraph m) (⊥ : SimpleGraph (Fin 1))
            (⊥ : SimpleGraph (Fin n))
          obtain ⟨e3⟩ := iso_bot_sum_bot_fin (a := 1) (b := n)
          obtain ⟨e4⟩ := iso_bot_cast (show 1 + n = Nat.card (c.suppᶜ : Set V) by omega)
          obtain ⟨e5⟩ := iso_bot_fin (A := (c.suppᶜ : Set V))
          have eG' : (⊥ : SimpleGraph (c.suppᶜ : Set V)) ≃g G' := by rw [hG'_bot]
          obtain ⟨e6⟩ := iso_sum_congr ec.symm ((e3.trans e4).trans (e5.symm.trans eG'))
          exact ⟨((e1.trans e2).trans e6).trans e_split.symm⟩
        · intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          change 0 = 1 at hv
          omega
      · obtain ⟨W', D₂, hD₂, ⟨e₂⟩, r₁, r₂, hr_ne, hr₁, hr₂⟩ :=
          ih G' (by omega) hG'_bot hvalid'
        let D := glueOneSink (pathOneSinkGadget m) (Fin.last m) D₂ r₁
        refine ⟨_, D, glueOneSink_isAcyclicDegreeBounded
          (pathOneSinkGadget_isAcyclicDegreeBounded m) hD₂
          (pathOneSinkGadget_isSink_last m) hr₁, ?_, .inl 0, .inl ⟨1, by omega⟩, ?_,
          glueOneSink_isSource_inl hr₁ (pathOneSinkGadget_isSource_zero m),
          glueOneSink_isSource_inl hr₁ (pathOneSinkGadget_isSource_one hm)⟩
        · obtain ⟨e_path⟩ := iso_induce_compl_singleton_of_sum_bot_one
            (pathOneSinkGadgetCompetitionIso hm)
            (pathOneSinkGadgetCompetitionIso_last hm)
          have e_glue := glueOneSinkCompetitionIso (pathOneSinkGadget_isSink_last m) hr₁
          obtain ⟨e_sum⟩ := iso_sum_congr (e_path.trans ec.symm) e₂
          exact ⟨(e_glue.symm.trans e_sum).trans e_split.symm⟩
        · intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          change 0 = 1 at hv
          omega

/-- Sharp `(2, 2)` competition-graph characterization: a finite simple graph `G` is a `(2, 2)`
competition graph if and only if `ValidTwoTwoCompetitionCondition G` holds. -/
theorem isAcyclicCompetitionGraph_two_two_iff [Finite V] {G : SimpleGraph V} :
    G.IsAcyclicCompetitionGraph 2 2 ↔ ValidTwoTwoCompetitionCondition G := by
  refine ⟨validTwoTwoCompetitionCondition_of_isAcyclicCompetitionGraph, fun hvalid ↦ ?_⟩
  by_cases hbot : G = ⊥
  · rw [hbot]; exact isAcyclicCompetitionGraph_bot 2 2
  · obtain ⟨W, D, hD, ⟨e⟩, -⟩ :=
      realize_valid_nontrivial (componentCount G) G le_rfl hbot hvalid
    exact isAcyclicCompetitionGraph_of_iso hD e

/-- Refutation of the literal statement of `thm:competition`: `G.IsAcyclicCompetitionGraph 2 2` is
not equivalent to `theorem_competition_literal_claim G` over all finite graphs. -/
theorem not_forall_isAcyclicCompetitionGraph_iff_theorem_competition_literal_claim :
    ¬ (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsAcyclicCompetitionGraph 2 2 ↔ theorem_competition_literal_claim G) := by
  intro h
  have h3 := (h (Fin 3 ⊕ Fin 1) (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))).mpr
    counterexample_cycleThree_sum_bot_literal.2
  exact counterexample_cycleThree_sum_bot_literal.1 h3

end RepairedCharacterization

end Papers.arxiv_2405_13363
